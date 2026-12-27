#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""edificio.py - Fase 1: gera o DXF de verificacao (areas, envolvente exterior, envidracados, ENU, SR, pavimentos, coberturas). Fase 2: medicoes."""
from shapely.ops import nearest_points
import argparse, collections, json, math, os, re, subprocess, sys
import ezdxf
from ezdxf.enums import TextEntityAlignment
import shapely
from shapely import affinity
from shapely.geometry import LineString, Point, Polygon, box
from shapely.ops import polygonize, unary_union

# ======================================================================================= leitura DWG
READ_MJS = """import { LibreDwg, Dwg_File_Type } from "@mlightcad/libredwg-web";
import fs from "fs";
const buf = fs.readFileSync(process.argv[2]);
const lib = await LibreDwg.create();
const ptr = lib.dwg_read_data(buf.buffer.slice(buf.byteOffset, buf.byteOffset + buf.byteLength), Dwg_File_Type.DWG);
const db = lib.convert(ptr);
fs.writeFileSync(process.argv[3], JSON.stringify(db, (k, v) => typeof v === "bigint" ? Number(v) : v));
"""
FROZEN = getattr(sys, "frozen", False)
BASE = os.path.dirname(sys.executable) if FROZEN else os.path.dirname(os.path.abspath(__file__))
CACHE = os.path.join(__import__("tempfile").gettempdir(), "gerar_plantas_cache") if FROZEN else os.path.expanduser("~/.cache/gerar_plantas")
def load_entities(path):
    if path.lower().endswith(".json"):
        return json.load(open(path))["entities"]
    os.makedirs(CACHE, exist_ok=True)
    out = os.path.join(CACHE, os.path.basename(path) + ".json")
    if not os.path.exists(path): raise SystemExit(f"Ficheiro nao encontrado: {path}")
    if not os.path.exists(out) or os.path.getmtime(out) < os.path.getmtime(path):
        if FROZEN:      # node.exe e node_modules vao embutidos no executavel
            pasta = sys._MEIPASS; node = os.path.join(pasta, "node.exe")
        else:
            pasta = CACHE; node = "node"
            if not os.path.isdir(os.path.join(CACHE, "node_modules", "@mlightcad")):
                subprocess.run(["npm", "install", "@mlightcad/libredwg-web"], cwd=CACHE, check=True, stdout=subprocess.DEVNULL, shell=(os.name == "nt"))
        mjs = os.path.join(pasta, "read.mjs"); open(mjs, "w").write(READ_MJS)
        subprocess.run([node, mjs, os.path.abspath(path), out], cwd=pasta, check=True, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    return json.load(open(out))["entities"]

# ======================================================================================= faces a partir das paredes
def cat_of(e):                       # categoria Revit guardada no xdata (-2000011 = paredes)
    for x in e.get("xdata") or []:
        v = x["value"]
        for i, it in enumerate(v):
            if it["code"] == 1070 and it["value"] == 2 and i + 1 < len(v): return v[i + 1]["value"]
    return None

def wall_lines(E, yr):
    """Linhas de parede: categoria Revit -2000011 se existir; senao, todas as LINE com >= 0.15 m."""
    def todas(cat):
        W = []
        for e in E:
            if e["type"] != "LINE" or (cat and cat_of(e) != "-2000011") or (not cat and (e.get("colorIndex") in (4, 5) or e.get("_porta"))): continue
            a, b = e["startPoint"], e["endPoint"]
            if not (yr[0] <= min(a["y"], b["y"]) and max(a["y"], b["y"]) <= yr[1]): continue
            if math.hypot(a["x"] - b["x"], a["y"] - b["y"]) < (1e-3 if cat else 0.15): continue
            W.append(((a["x"], a["y"]), (b["x"], b["y"])))
        return W
    W = todas(True)
    if len(W) >= 20: return W
    T = todas(False); vr = contornos_vermelhos(E, yr)
    return _estender_pontas(so_paredes(T, vb=unary_union(vr).boundary)) if vr else T

def _estender_pontas(W, maxd=1.0):
    """Pontas soltas de parede (sem nada a tocar) prolongam-se, ate maxd, ate encontrarem outra linha de parede."""
    if not W: return W
    vistos = set(); W2 = []
    for a, b in W:
        k = tuple(sorted(((round(a[0], 2), round(a[1], 2)), (round(b[0], 2), round(b[1], 2)))))
        if k not in vistos: vistos.add(k); W2.append((a, b))
    W = W2
    LS = [LineString(s) for s in W]; tree = shapely.STRtree(LS); out = list(W)
    for i, (a, b) in enumerate(W):
        d = math.hypot(b[0] - a[0], b[1] - a[1])
        if d < 1e-6: continue
        for e, o in ((a, b), (b, a)):
            pt = Point(e)
            if any(j != i and LS[j].distance(pt) < 0.03 for j in tree.query(pt.buffer(0.05))): continue
            u = ((e[0] - o[0]) / d, (e[1] - o[1]) / d)
            ray = LineString([e, (e[0] + u[0] * maxd, e[1] + u[1] * maxd)]); best = None
            for j in tree.query(ray):
                if j == i: continue
                x = ray.intersection(LS[j])
                if x.is_empty: continue
                dd = pt.distance(x)
                if dd > 0.03 and (best is None or dd < best[0]): best = (dd, nearest_points(pt, x)[1])
            if best: out.append((e, (best[1].x, best[1].y)))
    return out

def _dist_ok(dist, dmin, dmax, vb, a, b, a2, b2, lo, hi, ux, uy, t0):
    """Espessura valida de parede. Junto ao contorno vermelho do utilizador (uma das linhas assenta nele) aceita ate 0.9 m."""
    if dmin <= dist <= dmax: return True
    if vb is None or not (dmin <= dist <= 0.9) or hi - lo < 0.08: return False
    tm = (lo + hi) / 2
    pi = (a[0] + ux * (tm - t0), a[1] + uy * (tm - t0))
    pj = (a2[0] + ux * (tm - (a2[0] * ux + a2[1] * uy)), a2[1] + uy * (tm - (a2[0] * ux + a2[1] * uy)))
    return vb.distance(Point(pi)) < 0.08 or vb.distance(Point(pj)) < 0.08

def so_paredes(L, dmin=0.12, dmax=0.58, vb=None):
    """Parede = DUAS linhas paralelas a 0.25-0.50 m. Mantem so os troços de linha que tem uma paralela a essa distancia
    (mais pequenos restos <= 0.55 m nas pontas e tampas curtas entre linhas pareadas). Linhas isoladas (varandas, escadas,
    mobiliario) deixam de delimitar divisoes."""
    n = len(L)
    if n == 0: return L
    info = []
    for (a, b) in L:
        d = math.hypot(b[0] - a[0], b[1] - a[1]); ux, uy = (b[0] - a[0]) / d, (b[1] - a[1]) / d
        if ux < -1e-9 or (abs(ux) <= 1e-9 and uy < 0): ux, uy = -ux, -uy; a, b = b, a
        info.append((a, b, d, ux, uy))
    grupos = collections.defaultdict(list)
    for i, (a, b, d, ux, uy) in enumerate(info): grupos[round(math.degrees(math.atan2(uy, ux)) * 2)].append(i)
    def pareia(excl):
        marc = collections.defaultdict(list); lados = collections.defaultdict(set)
        for k, idx in grupos.items():
            cand = [j for j in idx + grupos.get(k - 1, []) + grupos.get(k + 1, []) if j not in excl]
            for i in idx:
                if i in excl: continue
                a, b, d, ux, uy = info[i]; nx, ny = -uy, ux; oi = a[0] * nx + a[1] * ny; t0i = a[0] * ux + a[1] * uy; t1i = t0i + d
                for j in cand:
                    if j == i: continue
                    a2, b2, d2, ux2, uy2 = info[j]
                    if abs(ux * uy2 - uy * ux2) > 0.012: continue
                    sd = a2[0] * nx + a2[1] * ny - oi; dist = abs(sd)
                    p0 = a2[0] * ux + a2[1] * uy; p1 = b2[0] * ux + b2[1] * uy
                    lo, hi = max(t0i, min(p0, p1)), min(t1i, max(p0, p1))
                    if not _dist_ok(dist, dmin, dmax, vb, a, b, a2, b2, lo, hi, ux, uy, t0i): continue
                    if hi - lo >= 0.08: marc[i].append((lo - t0i, hi - t0i)); lados[i].add(sd > 0)
        return marc, lados
    # escadas/degraus: linhas com paralelas a 0.25-0.5 m DOS DOIS LADOS; excluir em cascata
    excl = set()
    for _ in range(4):
        marc, lados = pareia(excl)
        novos = {i for i, l in lados.items() if len(l) == 2 and info[i][2] < 2.0}
        # linhas curtas (< 1.6 m) cujo parceiro foi excluido ficam sem par na iteracao seguinte
        if not novos: break
        excl |= novos
    marc, lados = pareia(excl)
    out = []; pares = []
    for i, (a, b, d, ux, uy) in enumerate(info):
        iv = sorted(marc.get(i, []))
        if not iv: continue
        m = []
        for lo, hi in iv:
            if m and lo <= m[-1][1] + 0.02: m[-1][1] = max(m[-1][1], hi)
            else: m.append([lo, hi])
        if m[0][0] <= 0.55: m[0][0] = 0.0
        if d - m[-1][1] <= 0.55: m[-1][1] = d
        for lo, hi in m:
            p = (a[0] + ux * lo, a[1] + uy * lo); q = (a[0] + ux * hi, a[1] + uy * hi)
            out.append((p, q)); pares.append((p, q))
    # tampas: linhas curtas (<= dmax + 0.05) cujas duas pontas tocam linhas pareadas
    pl = [LineString(s) for s in pares]; tree = shapely.STRtree(pl)
    def toca(pt):
        return len(tree.query(Point(pt).buffer(0.03), predicate="intersects")) > 0
    usadas = {(round(p[0], 3), round(p[1], 3), round(q[0], 3), round(q[1], 3)) for p, q in out}
    for i, (a, b, d, ux, uy) in enumerate(info):
        if d <= dmax + 0.05 and i not in marc and toca(a) and toca(b): out.append((a, b))
    return out

def gapfill(W, maxgap=3.6):          # fecha vaos (portas/janelas) entre segmentos colineares de parede
    groups = collections.defaultdict(list)
    for (a, b) in W:
        dx, dy = b[0] - a[0], b[1] - a[1]; L = math.hypot(dx, dy); ux, uy = dx / L, dy / L
        if ux < -1e-9 or (abs(ux) <= 1e-9 and uy < 0): ux, uy = -ux, -uy; a, b = b, a
        ang = round(math.degrees(math.atan2(uy, ux)) / 0.25); nx, ny = -uy, ux; off = a[0] * nx + a[1] * ny
        groups[(ang, round(off / 0.004))].append((a[0] * ux + a[1] * uy, b[0] * ux + b[1] * uy, ux, uy, nx, ny, off))
    out = []
    for k in sorted(groups):
        segs = list(groups[k]) + list(groups.get((k[0], k[1] + 1), []))
        segs.sort(); cur = segs[0][1]
        for s in segs[1:]:
            if 0.03 < s[0] - cur < maxgap:
                ux, uy, nx, ny, off = s[2], s[3], s[4], s[5], s[6]
                out.append(((cur * ux + off * nx, cur * uy + off * ny), (s[0] * ux + off * nx, s[0] * uy + off * ny)))
            cur = max(cur, s[1])
    return out

_INT = {}
def contornos_vermelhos(E, yr):
    """Polilinhas fechadas a vermelho (cor 1) desenhadas pelo utilizador pelo EXTERIOR das paredes exteriores."""
    P = []
    for e in E:
        if e["type"] == "LWPOLYLINE" and e.get("colorIndex") == 1 and (e.get("flag", 0) & 512) and len(e.get("vertices", [])) >= 3:
            try: g = Polygon([(v["x"], v["y"]) for v in e["vertices"]]).buffer(0)
            except Exception: continue
            if g.area > 3:
                r = g.representative_point()
                if yr[0] - 1 <= r.y <= yr[1] + 1: P.append(g)
    return P or None
def interior_edificio(E, yr):
    """Fora do Revit: contorno do edificio = paredes de DUAS linhas paralelas a 0.25-0.50 m (escadas e linhas simples ignoradas).
    Devolve (interior, faixas) ou None se nao houver paredes pareadas. interior = contorno preenchido menos as faixas das paredes."""
    k = (id(E), yr)
    if k in _INT: return _INT[k]
    res = None
    verm = contornos_vermelhos(E, yr)
    if verm is not None:
        # o utilizador marcou o contorno das paredes exteriores (polilinha vermelha, pelo exterior)
        region = unary_union(verm); T = None; Uall = None
        try:
            L = []
            for e in E:
                if e["type"] != "LINE" or e.get("colorIndex") in (4, 5) or e.get("_porta"): continue
                a, b = e["startPoint"], e["endPoint"]
                if math.hypot(a["x"] - b["x"], a["y"] - b["y"]) >= 0.15: L.append(((a["x"], a["y"]), (b["x"], b["y"])))
            fx = _faixas(L, dmax=0.58, vb=region.boundary, lim=2.0); thick = [q for q, d in fx if d >= 0.24 and region.buffer(0.05).contains(q)]
            if thick: T = unary_union(thick).buffer(0.01, join_style=2)
            Uall = unary_union([q for q, d in fx]).buffer(0.01, join_style=2) if fx else None
        except Exception: T = None
        res = (region.difference(T) if T is not None else region, Uall if Uall is not None else region.boundary.buffer(0.01))
        _INT[k] = res
        return res
    if len(wall_lines(E, yr)) and not any(cat_of(e) == "-2000011" for e in E if e["type"] == "LINE"):
        L = []
        for e in E:
            if e["type"] != "LINE" or e.get("colorIndex") in (4, 5) or e.get("_porta"): continue
            a, b = e["startPoint"], e["endPoint"]
            if not (yr[0] <= min(a["y"], b["y"]) and max(a["y"], b["y"]) <= yr[1]): continue
            if math.hypot(a["x"] - b["x"], a["y"] - b["y"]) >= 0.15: L.append(((a["x"], a["y"]), (b["x"], b["y"])))
        fx = _faixas(L); strips = [p for p, _ in fx]
        if strips:
            U = unary_union(strips).buffer(0.01, join_style=2)
            T = unary_union([p for p, d in fx if d >= 0.24]).buffer(0.01, join_style=2)
            C = U.buffer(1.8, join_style=2).buffer(-1.8, join_style=2)
            parts = [Polygon(g.exterior) for g in (C.geoms if C.geom_type == "MultiPolygon" else [C]) if g.geom_type == "Polygon" and g.area > 6]
            if parts: res = (unary_union(parts).difference(T), U)
    _INT[k] = res
    return res

def _faixas(L, dmin=0.12, dmax=0.52, vb=None, lim=1e9):
    info = []
    for (a, b) in L:
        d = math.hypot(b[0] - a[0], b[1] - a[1]); ux, uy = (b[0] - a[0]) / d, (b[1] - a[1]) / d
        if ux < -1e-9 or (abs(ux) < 1e-9 and uy < 0): ux, uy = -ux, -uy; a, b = b, a
        info.append((a, b, d, ux, uy))
    gr = collections.defaultdict(list)
    for i, t in enumerate(info): gr[round(math.degrees(math.atan2(t[4], t[3])) * 2)].append(i)
    def pareia(excl):
        P = []; lados = collections.defaultdict(set)
        for k, idx in gr.items():
            cand = [j for j in idx + gr.get(k + 1, []) if j not in excl]
            for i in idx:
                if i in excl: continue
                a, b, d, ux, uy = info[i]; nx, ny = -uy, ux; oi = a[0] * nx + a[1] * ny; t0 = a[0] * ux + a[1] * uy
                for j in cand:
                    if j == i: continue
                    a2, b2, d2, ux2, uy2 = info[j]
                    if abs(ux * uy2 - uy * ux2) > 0.012: continue
                    sd = a2[0] * nx + a2[1] * ny - oi
                    p0 = a2[0] * ux + a2[1] * uy; p1 = b2[0] * ux + b2[1] * uy
                    lo, hi = max(t0, min(p0, p1)), min(t0 + d, max(p0, p1))
                    if not _dist_ok(abs(sd), dmin, dmax, vb, a, b, a2, b2, lo, hi, ux, uy, t0): continue
                    if hi - lo >= 0.3:
                        P.append((i, j, lo, hi, sd, ux, uy, nx, ny, oi)); lados[i].add(sd > 0); lados[j].add(sd < 0)
        return P, lados
    excl = set()
    for _ in range(4):               # escadas: paralelas nos dois lados -> excluir em cascata
        P, lados = pareia(excl)
        novos = {i for i, l in lados.items() if len(l) == 2 and info[i][2] < lim}
        if not novos: break
        excl |= novos
    P, _ = pareia(excl)
    out = []
    for (i, j, lo, hi, sd, ux, uy, nx, ny, oi) in P:
        q = [(ux * lo + nx * oi, uy * lo + ny * oi), (ux * hi + nx * oi, uy * hi + ny * oi),
             (ux * hi + nx * (oi + sd), uy * hi + ny * (oi + sd)), (ux * lo + nx * (oi + sd), uy * lo + ny * (oi + sd))]
        pg = Polygon(q)
        if pg.is_valid and pg.area > 0: out.append((pg, abs(sd)))
    return out

def build_faces(E, yr):
    W = wall_lines(E, yr)
    u = unary_union(shapely.set_precision(unary_union([LineString(s) for s in W + gapfill(W)]), 0.002, mode="pointwise"))
    F = list(polygonize(u))
    it = interior_edificio(E, yr)
    if it is None: return F
    inner = it[0]; out = []; Uw = it[1]
    for f in F:
        if f.area < 0.05 or not inner.intersects(f): continue
        if Uw is not None and f.area < 60 and f.intersection(Uw).area > 0.5 * f.area: continue     # faixa de parede, nao divisao
        if f.area > 250 and not inner.contains(f.representative_point()): continue
        g = f.intersection(inner)
        for p in (g.geoms if g.geom_type in ("MultiPolygon", "GeometryCollection") else [g]):
            if p.geom_type == "Polygon" and p.area > 0.05 and inner.contains(p.representative_point()): out.append(p)
    return out

def face_at(F, x, y):
    c = [f for f in F if f.area > 1.5 and f.contains(Point(x, y))]
    if not c: raise SystemExit(f"nenhuma face em ({x},{y}); use --faces para ver as faces")
    return max(c, key=lambda f: f.area)

def clean(poly, tol=0.004):
    if poly.geom_type == "MultiPolygon": poly = max(poly.geoms, key=lambda g: g.area)
    return Polygon(poly.simplify(tol).exterior.coords)

def union_faces(F, pts):
    return clean(unary_union([face_at(F, *p) for p in pts]).buffer(0.003, join_style=2).buffer(-0.003, join_style=2))

# ======================================================================================= classificacao das paredes
def ring_edges(poly):
    p = poly if poly.exterior.is_ccw else Polygon(list(poly.exterior.coords)[::-1])
    c = list(p.exterior.coords)
    return [(c[i], c[i + 1]) for i in range(len(c) - 1)]
def clusters_y(E, gap=4.0):
    """Pisos = grupos de divisoes (faces fechadas e grossas) separados verticalmente por mais de 4 m."""
    fs = sorted([f.bounds for f in build_faces(E, (-1e9, 1e9)) if 1.2 <= f.area < 150 and not f.buffer(-0.4).is_empty], key=lambda b: b[1])
    out = []
    for b in fs:
        if out and b[1] - out[-1][1] <= gap: out[-1][1] = max(out[-1][1], b[3]); out[-1][2] += 1
        else: out.append([b[1], b[3], 1])
    return [(a - 1.0, b + 1.0) for a, b, n in out if n >= 3]

def _norm_nome(t):
    t = t.strip().upper()
    if t in ("IS", "I.S.", "I.S", "WC", "INSTALACAO SANITARIA", "INSTALAÇÃO SANITÁRIA"): return "I.S."
    return "" if t == "ROOM NAME" else t

def _closing(p, r=0.06):
    return clean(p.buffer(r, join_style=2).buffer(-r, join_style=2))

def _melhor_corte(poly, E, alvos):
    """alvos: [(ponto, area)]. Procura uma linha vertical/horizontal do DWG que divida o poligono com as areas pedidas."""
    minx, miny, maxx, maxy = poly.bounds; cortes = set()
    for e in E:
        if e["type"] != "LINE": continue
        a, b = e["startPoint"], e["endPoint"]
        if abs(a["x"] - b["x"]) < 2e-3 and abs(a["y"] - b["y"]) >= 0.8 and minx + 0.25 < a["x"] < maxx - 0.25 and min(a["y"], b["y"]) < maxy and max(a["y"], b["y"]) > miny: cortes.add(("v", round(a["x"], 3)))
        if abs(a["y"] - b["y"]) < 2e-3 and abs(a["x"] - b["x"]) >= 0.8 and miny + 0.25 < a["y"] < maxy - 0.25 and min(a["x"], b["x"]) < maxx and max(a["x"], b["x"]) > minx: cortes.add(("h", round(a["y"], 3)))
    melhor = None
    for t, c in cortes:
        bx = (box(minx - 1, miny - 1, c, maxy + 1), box(c, miny - 1, maxx + 1, maxy + 1)) if t == "v" else (box(minx - 1, miny - 1, maxx + 1, c), box(minx - 1, c, maxx + 1, maxy + 1))
        pa, pb = poly.intersection(bx[0]), poly.intersection(bx[1])
        if pa.is_empty or pb.is_empty: continue
        if len(alvos) == 2:
            for x, y in ((pa, pb), (pb, pa)):
                if x.contains(Point(alvos[0][0])) and y.contains(Point(alvos[1][0])):
                    err = abs(x.area - alvos[0][1]) + abs(y.area - alvos[1][1])
                    if melhor is None or err < melhor[0]: melhor = (err, [x, y])
        else:
            for x, y in ((pa, pb), (pb, pa)):
                if x.contains(Point(alvos[0][0])) and y.area >= 1.5:
                    err = abs(x.area - alvos[0][1])
                    if melhor is None or err < melhor[0]: melhor = (err, [x, y])
    if melhor and melhor[0] <= 0.06 * sum(a for _, a in alvos) + 0.35: return melhor[1]
    return None
def add_base(msp, E, dx=0.0, dy=0.0):
    P = lambda p: (p["x"], p["y"])
    def attrs(e):
        c = e.get("colorIndex", 256); return {"layer": "0", "color": c if 0 <= c <= 256 else 256}
    n0 = len(msp); new = []
    for e in E:
        t = e["type"]
        if t == "LWPOLYLINE" and e.get("colorIndex") == 1 and (e.get("flag", 0) & 512): continue     # contorno vermelho do utilizador
        try:
            if t == "LINE": x = msp.add_line(P(e["startPoint"]), P(e["endPoint"]), dxfattribs=attrs(e))
            elif t == "ARC": x = msp.add_arc(P(e["center"]), e["radius"], math.degrees(e["startAngle"]), math.degrees(e["endAngle"]), dxfattribs=attrs(e))
            elif t == "CIRCLE": x = msp.add_circle(P(e["center"]), e["radius"], dxfattribs=attrs(e))
            elif t == "ELLIPSE":
                ma = e["majorAxisEndPoint"]
                x = msp.add_ellipse((e["center"]["x"], e["center"]["y"], 0), major_axis=(ma["x"], ma["y"], 0), ratio=e["axisRatio"],
                                    start_param=e["startAngle"], end_param=e["endAngle"], dxfattribs=attrs(e))
            elif t == "SPLINE": x = msp.add_open_spline([(p["x"], p["y"], 0) for p in e["controlPoints"]], degree=e["degree"], knots=e["knots"], dxfattribs=attrs(e))
            elif t == "LWPOLYLINE":
                x = msp.add_lwpolyline([(v["x"], v["y"], v.get("bulge", 0)) for v in e["vertices"]], format="xyb", close=bool(e["flag"] & 512), dxfattribs=attrs(e))
            elif t == "MTEXT":
                a = attrs(e); a.update({"insert": P(e["insertionPoint"]), "char_height": e["textHeight"], "attachment_point": e.get("attachmentPoint", 1)})
                x = msp.add_mtext(e["text"], dxfattribs=a)
            else: continue
            new.append(x)
        except Exception: pass
    if dx or dy:
        for x in new: x.translate(dx, dy, 0)
    return len(new)

def txt(msp, s, x, y, h, layer, color=None):
    t = msp.add_text(s, height=h, dxfattribs={"layer": layer}); t.set_placement((x, y), align=TextEntityAlignment.MIDDLE_CENTER)
    if color is not None: t.dxf.color = color
    return t

def quad(m): return [(0, (0, 0), (0, m), []), (90, (0, 0), (-m, 0), [])]     # trama quadrada (offsets em WCS)
def obl(m): return [(45, (0, 0), (-m * 0.70710678, m * 0.70710678), [])]        # trama a 45 graus

# ======================================================================================= respostas (perguntas ao utilizador)
RESP = {}; RESP_PATH = "respostas.json"
RING = ["N", "NE", "E", "SE", "S", "SO", "O", "NO"]
ALIAS = {"NW": "NO", "SW": "SO", "W": "O", "L": "E", "NORTE": "N", "SUL": "S", "ESTE": "E", "OESTE": "O"}
def norm_ori(s):
    s = str(s).upper().strip().replace("Ó", "O"); s = ALIAS.get(s, s); return s if s in RING else None
def ori_de(nx, ny, topo):           # orientacao (8) de uma normal exterior, dado a orientacao do "topo" do desenho
    k = int(round((90 - math.degrees(math.atan2(ny, nx))) / 45.0)) % 8
    return RING[(RING.index(topo) + k) % 8]
def guardar():
    try: json.dump(RESP, open(RESP_PATH, "w", encoding="utf-8"), ensure_ascii=False, indent=1)
    except Exception: pass
def perg(chave, texto, defeito=None, tipo="s", validos=None):
    if chave in RESP: return RESP[chave]
    while True:
        try: s = input(texto + (f" [{defeito}]" if defeito not in (None, "") else "") + ": ").strip().strip('"')
        except EOFError: raise SystemExit(f"Falta a resposta '{chave}' (execucao sem teclado).")
        if s == "":
            if defeito is None: continue
            v = defeito
        else:
            try: v = float(s.replace(",", ".")) if tipo == "f" else int(s) if tipo == "i" else s
            except ValueError: print("   valor invalido"); continue
        if tipo == "o":
            v = norm_ori(v)
            if v is None: print("   use N, NE, E, SE, S, SO, O ou NO"); continue
        if validos is not None and v not in validos: print("   opcoes:", validos); continue
        RESP[chave] = v; guardar(); return v


def snap_poly(poly, tol=0.05):
    """Alinha vertices quase coincidentes (degraus < 5 cm) para o contorno ficar sempre ortogonal."""
    pts = list(poly.exterior.coords)[:-1]
    def cl(vals):
        vs = sorted(set(round(v, 4) for v in vals)); gs = [[vs[0]]]
        for v in vs[1:]:
            if v - gs[-1][-1] <= tol: gs[-1].append(v)
            else: gs.append([v])
        return {v: sorted(g)[len(g) // 2] for g in gs for v in g}
    mx = cl([p[0] for p in pts]); my = cl([p[1] for p in pts]); r = []
    for p in pts:
        q = (mx[round(p[0], 4)], my[round(p[1], 4)])
        if not r or q != r[-1]: r.append(q)
    if len(r) > 1 and r[0] == r[-1]: r.pop()
    ch = True
    while ch and len(r) > 3:
        ch = False
        for i in range(len(r)):
            a, b, c = r[i - 1], r[i], r[(i + 1) % len(r)]
            if abs((b[0] - a[0]) * (c[1] - b[1]) - (b[1] - a[1]) * (c[0] - b[0])) < 1e-9: r.pop(i); ch = True; break
    P = Polygon(r) if len(r) >= 3 else poly
    return P if P.is_valid and P.area > 0.6 * poly.area else poly

# ======================================================================================= divisoes de um piso
def detetar_divisoes(E, yr, nome_piso, marks=()):
    F = build_faces(E, yr); W = wall_lines(E, yr)
    G = [g for g in gapfill(W) if math.hypot(g[1][0] - g[0][0], g[1][1] - g[0][1]) >= 0.5]
    cand = [i for i, f in enumerate(F) if 1.2 <= f.area < 250 and not f.buffer(-0.4).is_empty]
    tx = [(e["insertionPoint"]["x"], e["insertionPoint"]["y"], e["text"].replace("\n", " ").strip()) for e in E
          if e["type"] == "MTEXT" and yr[0] <= e["insertionPoint"]["y"] <= yr[1]]
    areas = [(x, y, float(m.group(1))) for x, y, t in tx for m in [re.match(r"^([\d.]+) m²$", t)] if m]
    nomes = [(x, y, _norm_nome(t)) for x, y, t in tx if not re.match(r"^[\d.]+( m²)?$", t) and len(t) > 2]
    aviso = []; lab = collections.defaultdict(list)
    for x, y, a in areas:
        nm = min(((abs(nx - x) + abs(ny - y), n) for nx, ny, n in nomes if abs(nx - x) < 0.9 and abs(ny - y) < 0.9), default=(0, ""))[1]
        for px, py in ((x + 0.25, y - 0.1), (x + 0.3, y + 0.35)):
            hit = [i for i in cand if F[i].contains(Point(px, py))]
            if hit: lab[hit[0]].append(((px, py), a, nm)); break
    nodes = []
    for i in cand:
        f = F[i]; L = lab.get(i, [])
        if len(L) == 2 and f.area > sum(a for _, a, _ in L) * 0.9:
            r = _melhor_corte(f, E, [(L[0][0], L[0][1]), (L[1][0], L[1][1])])
            if r:
                for part, (pt, a, nm) in zip(r, L): nodes.append(dict(poly=_closing(part), alab=a, name=nm))
                continue
            aviso.append(f"{nome_piso}: {L[0][2]} e {L[1][2]} ficaram juntas (nao consegui separar)")
            nodes.append(dict(poly=_closing(f), alab=L[0][1] + L[1][1], name=L[0][2] + " + " + L[1][2])); continue
        if len(L) == 1 and f.area > L[0][1] * 1.08 + 0.4:
            r = _melhor_corte(f, E, [(L[0][0], L[0][1])])
            if r:
                nodes.append(dict(poly=_closing(r[0]), alab=L[0][1], name=L[0][2])); nodes.append(dict(poly=_closing(r[1]), alab=None, name="")); continue
            aviso.append(f"{nome_piso}: {L[0][2] or 'divisao'} tem {f.area:.2f} m2 mas a etiqueta diz {L[0][1]} m2 (pode incluir outra divisao aberta)")
        nodes.append(dict(poly=_closing(f), alab=L[0][1] if L else None, name=L[0][2] if L else ""))
    if not areas:       # DWG sem etiquetas de area: junta faces pequenas (ex. banheira) a divisao vizinha e usa os TEXT como nomes
        usados = set(cand); env = unary_union([F[i] for i in cand]).buffer(0.25).buffer(-0.25)
        casca = [Polygon(f.exterior) for f in F if len(f.interiors) > 0 and f.area > 1.0]
        if casca: env = unary_union(casca).buffer(-0.30)
        for i, f in enumerate(F):
            if i in usados or not (0.08 <= f.area < 1.2) or f.buffer(-0.08).is_empty or not nodes: continue
            if any(m["poly"].intersection(f).area > 0.3 * f.area for m in marks): continue     # nicho marcado como ENU: nao se funde
            sh = [(f.boundary.intersection(n["poly"].buffer(0.03)).length, n) for n in nodes]; best = max(sh, key=lambda t: t[0])
            if best[0] >= 0.3 and min(f.bounds[2] - f.bounds[0], f.bounds[3] - f.bounds[1]) >= 0.40:     # faces finas (< 40 cm) sao reentrancias de janelas/paredes: nao se fundem
                best[1]["poly"] = _closing(unary_union([best[1]["poly"], f]), 0.08)
        for n in nodes: n["poly"] = snap_poly(n["poly"])
    tt = [(e["startPoint"]["x"], e["startPoint"]["y"], _norm_nome(e["text"])) for e in E if e["type"] == "TEXT" and yr[0] <= e["startPoint"]["y"] <= yr[1]] + nomes
    for n in nodes:
        if not n["name"]:
            for x, y, t in tt:
                if t and not t.startswith("PLANTA") and n["poly"].contains(Point(x, y)): n["name"] = t; break
    nodes.sort(key=lambda n: (-round(n["poly"].centroid.y / 3.0), n["poly"].centroid.x))     # leitura: de cima para baixo, da esquerda para a direita
    for n in nodes: n["name"] = n["name"] or "DIVISAO"
    return F, G, nodes, aviso

# ======================================================================================= paredes exteriores
def classificar(rooms, excl, marks, foot, step=0.02, maxd=1.0, sub=0.05):
    from shapely.geometry.polygon import orient
    out = []
    for ri, r in enumerate(rooms):
        P = orient(r["poly"], 1.0); aneis = [list(P.exterior.coords)] + [list(h.coords) for h in P.interiors]
        for c in aneis:
          for a, b in [(c[i_], c[i_ + 1]) for i_ in range(len(c) - 1)]:
            L = math.hypot(b[0] - a[0], b[1] - a[1])
            if L < 0.03: continue
            ux, uy = (b[0] - a[0]) / L, (b[1] - a[1]) / L; nx, ny = uy, -ux
            n = max(1, int(round(L / sub))); labs = []
            for i in range(n):
                t = (i + 0.5) / n * L; px, py = a[0] + ux * t, a[1] + uy * t; lab = None; d = step
                while d <= maxd and lab is None:
                    q = Point(px + nx * d, py + ny * d)
                    for rj, o in enumerate(rooms):
                        if rj != ri and o["poly"].contains(q): lab = ("room", rj); break
                    if lab is None:
                        for mj, m in enumerate(marks):
                            if m["poly"].contains(q): lab = ("mark", mj); break
                    if lab is None:
                        for ej, e in enumerate(excl):
                            if e["poly"].contains(q): lab = ("ext", -1); break
                    d += step
                if lab is None: lab = ("none", -1) if foot.contains(Point(px + nx * 0.9, py + ny * 0.9)) else ("ext", -1)
                labs.append(lab)
            runs = []
            for i, lab in enumerate(labs):
                if runs and runs[-1][0] == lab: runs[-1][2] = i + 1
                else: runs.append([lab, i, i + 1])
            if L > 0.4:
                merged = []
                for r_ in runs:
                    if merged and (r_[2] - r_[1]) * L / n < 0.10: merged[-1][2] = r_[2]
                    elif merged and merged[-1][0] == r_[0]: merged[-1][2] = r_[2]
                    else: merged.append(r_)
                runs = merged
            for lab, i0, i1 in runs:
                t0, t1 = i0 / n * L, i1 / n * L
                p = (a[0] + ux * t0, a[1] + uy * t0); q = (a[0] + ux * t1, a[1] + uy * t1)
                if lab[0] == "ext" and t1 - t0 >= 0.5: out.append(dict(kind="EXT", ref=-1, p=p, q=q, room=ri, n=(nx, ny)))
                elif lab[0] == "mark" and t1 - t0 >= 0.3:
                    m = marks[lab[1]]; out.append(dict(kind=m["kind"], enu=m.get("nome"), ref=lab[1], p=p, q=q, room=ri, n=(nx, ny)))
                elif lab[0] == "room" and t1 - t0 >= 0.3: out.append(dict(kind="ROOM", ref=lab[1], p=p, q=q, room=ri, n=(nx, ny)))
    return out

def detetar_marcas(E, yr, pre):
    """Espacos desenhados pelo utilizador no DWG: azul (cor 5) = ENU, ciano (cor 4) = solo. Poligonos fechados ou linhas que fecham."""
    res = []
    for cor, kind in ((5, "ENU"), (4, "SOLO")):
        polys = []; L = []
        for e in E:
            if e.get("colorIndex") != cor: continue
            if e["type"] == "LWPOLYLINE" and len(e["vertices"]) >= 3: polys.append(Polygon([(v["x"], v["y"]) for v in e["vertices"]]).buffer(0))
            elif e["type"] == "LINE": L.append(LineString([(e["startPoint"]["x"], e["startPoint"]["y"]), (e["endPoint"]["x"], e["endPoint"]["y"])]))
        if L: polys += list(polygonize(shapely.set_precision(unary_union(L), 0.002)))
        for p in polys:
            if p.is_empty or p.area < 0.2 or not (yr[0] <= p.centroid.y <= yr[1]): continue
            if p.geom_type == "MultiPolygon": p = max(p.geoms, key=lambda g: g.area)
            res.append(dict(kind=kind, poly=p, nome=None))
    k = 0
    for m in res:
        if m["kind"] != "ENU": continue
        k += 1; nm = ""
        for e in E:
            if e["type"] in ("TEXT", "MTEXT"):
                q = e["startPoint"] if e["type"] == "TEXT" else e["insertionPoint"]
                if m["poly"].contains(Point(q["x"], q["y"])) and not re.match(r"^[\d.]+( m²)?$", e["text"].strip()): nm = _norm_nome(e["text"]) or nm; break
        m["nome"] = nm or perg(f"{pre}enu_{k}", f"ENU desenhado sem nome (perto de x={m['poly'].centroid.x:.1f}, y={m['poly'].centroid.y:.1f}) - nome", f"ENU{k}")
    return res

def detetar_janelas(G, foot, rooms, topo, marks=()):
    cs = []
    for p, q in G:
        L = math.hypot(q[0] - p[0], q[1] - p[1])
        if not 0.6 <= L <= 4.5: continue
        mx, my = (p[0] + q[0]) / 2, (p[1] + q[1]) / 2; ux, uy = (q[0] - p[0]) / L, (q[1] - p[1]) / L
        for sg in (1, -1):
            nx, ny = -uy * sg, ux * sg
            if not foot.contains(Point(mx + nx * 0.9, my + ny * 0.9)) and foot.contains(Point(mx - nx * 0.1, my - ny * 0.1)):
                u = (-ny, nx); t = sorted((p[0] * u[0] + p[1] * u[1], q[0] * u[0] + q[1] * u[1]))
                cs.append(dict(ori=ori_de(nx, ny, topo), n=(round(nx, 2), round(ny, 2)), u=u, t0=t[0], t1=t[1], o=mx * nx + my * ny))
    wins = []
    for ori in RING:
        for n in sorted({c["n"] for c in cs if c["ori"] == ori}):
            cl = sorted([c for c in cs if c["ori"] == ori and c["n"] == n], key=lambda c: c["t0"]); grupos = []
            for c in cl:
                for g in grupos:
                    if abs(g["o"] - c["o"]) < 0.9 and c["t0"] <= g["t1"] + 0.12 and c["t1"] >= g["t0"] - 0.12:
                        g["t0"] = min(g["t0"], c["t0"]); g["t1"] = max(g["t1"], c["t1"]); g["o"] = max(g["o"], c["o"]); break
                else: grupos.append(dict(c))
            wins.extend(grupos)
    keep = []
    for w in wins:
        tm = (w["t0"] + w["t1"]) / 2; M = Point(w["u"][0] * tm + w["n"][0] * w["o"], w["u"][1] * tm + w["n"][1] * w["o"])
        out_ = Point(M.x + w["n"][0] * 0.6, M.y + w["n"][1] * 0.6)
        if w["t1"] - w["t0"] >= 0.5 and any(r["poly"].distance(M) <= 0.7 for r in rooms) and not any(m["poly"].contains(out_) for m in marks):
            w.update(tipo="E", dest=("EXT", None), room=min(rooms, key=lambda r: r["poly"].distance(M))["name"]); keep.append(w)
    return keep

def janelas_simbolo(E, yr, foot, rooms, marks, topo):
    """Janela = 2+ linhas finas e paralelas, a meio da espessura da parede, com uma linha perpendicular (ombreira) de cada lado."""
    H, V = [], []
    for e in E:
        if e["type"] != "LINE" or e.get("colorIndex") in (4, 5): continue
        a, b = e["startPoint"], e["endPoint"]
        if not (yr[0] <= min(a["y"], b["y"]) and max(a["y"], b["y"]) <= yr[1]): continue
        if abs(a["y"] - b["y"]) < 2e-3 and abs(a["x"] - b["x"]) > 0.04: H.append((a["y"], min(a["x"], b["x"]), max(a["x"], b["x"])))
        elif abs(a["x"] - b["x"]) < 2e-3 and abs(a["y"] - b["y"]) > 0.04: V.append((a["x"], min(a["y"], b["y"]), max(a["y"], b["y"])))
    out = []
    for eixo, glass, jam in (("h", H, V), ("v", V, H)):
        grupos = collections.defaultdict(list)
        for c, a0, a1 in glass:
            if 0.3 <= a1 - a0 <= 4.5: grupos[(round(a0, 2), round(a1, 2))].append(c)
        for (a0, a1), cs in grupos.items():
            cs.sort()
            for k0 in range(len(cs)):
                cl = [c for c in cs[k0:] if c - cs[k0] <= 0.12]
                if len(cl) < 2: continue
                cm = sum(cl) / len(cl)
                # ombreiras de cada lado
                jl = [(j, ja, jb) for j, ja, jb in jam if abs(j - a0) < 0.03 and ja - 0.02 <= cm <= jb + 0.02 and jb - ja >= 0.08]
                jr = [(j, ja, jb) for j, ja, jb in jam if abs(j - a1) < 0.03 and ja - 0.02 <= cm <= jb + 0.02 and jb - ja >= 0.08]
                if not jl or not jr: continue
                lo = max(min(x[1] for x in jl), min(x[1] for x in jr)) if False else min(jl[0][1], jr[0][1]); hi = max(jl[0][2], jr[0][2])
                out.append((eixo, a0, a1, lo, hi, cm)); break
    wins = []; vistos = set()
    for eixo, a0, a1, lo, hi, cm in out:
        if (eixo, round(a0, 1), round(a1, 1), round(cm, 1)) in vistos: continue
        vistos.add((eixo, round(a0, 1), round(a1, 1), round(cm, 1)))
        esp = hi - lo; ctr = (lo + hi) / 2
        for sg in (1, -1):
            n = (0.0, float(sg)) if eixo == "h" else (float(sg), 0.0)
            cx, cy = ((a0 + a1) / 2, ctr) if eixo == "h" else (ctr, (a0 + a1) / 2)
            pout = Point(cx + n[0] * (esp / 2 + 0.9), cy + n[1] * (esp / 2 + 0.9)); pin = Point(cx - n[0] * (esp / 2 + 0.3), cy - n[1] * (esp / 2 + 0.3))
            if not foot.contains(pout) and foot.contains(pin):
                u = (-n[1], n[0]); t = sorted((cx * u[0] + cy * u[1] - (a1 - a0) / 2, cx * u[0] + cy * u[1] + (a1 - a0) / 2))
                o = cx * n[0] + cy * n[1] + esp / 2
                M = Point(cx + n[0] * esp / 2, cy + n[1] * esp / 2); out_ = Point(M.x + n[0] * 0.6, M.y + n[1] * 0.6)
                if any(r["poly"].distance(M) <= 0.7 for r in rooms):
                    dest = ("EXT", None)
                    for m in marks:
                        if m["poly"].contains(out_): dest = ("ENU", m["nome"]) if m["kind"] == "ENU" else None; break
                    if dest: wins.append(dict(tipo="E", ori=ori_de(n[0], n[1], topo), n=n, u=u, t0=t[0], t1=t[1], o=o, dest=dest, room=min(rooms, key=lambda r: r["poly"].distance(M))["name"]))
                break
    return wins

# ======================================================================================= leitura de um piso
def pontos_ent(e):
    t = e["type"]
    if t == "LINE": p = e["startPoint"]
    elif t in ("ARC", "CIRCLE", "ELLIPSE"): p = e["center"]
    elif t == "MTEXT": p = e["insertionPoint"]
    elif t == "TEXT": p = e["startPoint"]
    elif t == "LWPOLYLINE": p = e["vertices"][0]
    elif t == "SPLINE": p = e["controlPoints"][0]
    else: return None
    return p["x"], p["y"]

def ler_piso(k, n_pisos, topo):
    pre = f"p{k}_"
    nome = f"PISO {perg(pre + 'nome', f'Piso {k}/{n_pisos} - numero ou nome do piso (ex. 0, 1, 2)', str(k - 1))}"
    fich = perg(pre + "dwg", f"{nome} - ficheiro DWG da planta (arraste-o para aqui)")
    E = load_entities(fich)
    portas = marcar_portas(E)
    cl = clusters_y(E)
    if not cl: raise SystemExit(f"{fich}: nao encontrei divisoes (paredes fechadas). Se nao for um DWG exportado do Revit, diga-me.")
    ic = 1
    if len(cl) > 1: ic = perg(pre + "cluster", f"O ficheiro tem {len(cl)} plantas. Qual e deste piso? (1 = a de baixo)", 1, "i", list(range(1, len(cl) + 1)))
    yr = cl[ic - 1]
    pd = perg(pre + "pd", f"{nome} - pe-direito (m)", 2.7, "f")
    hv = perg(pre + "hv", f"{nome} - altura dos envidracados (m)", 2.2, "f")
    hp = perg(pre + "hp", f"{nome} - altura das portas (m)", 2.0, "f")
    marks = detetar_marcas(E, yr, pre)
    F, G, nodes, avisos = detetar_divisoes(E, yr, nome, marks)
    # a polilinha rosa segue o contorno interior das paredes: moveis/sanitarios/bancas dentro do espaco nao abrem "buracos"
    for n in nodes:
        P_ = n["poly"]
        if P_.geom_type == "Polygon" and P_.interiors:
            outros = [m_["poly"] for m_ in nodes if m_ is not n]
            buracos = [h for h in P_.interiors if any(Polygon(h).buffer(0.01).contains(o_.representative_point()) for o_ in outros)]
            n["poly"] = Polygon(P_.exterior, buracos)
    if marks:
        mu = unary_union([m["poly"] for m in marks]); novos = []
        for n in nodes:
            p = n["poly"]; it = p.intersection(mu).area
            if it > 0.5 * p.area: continue
            if it > 0.01:
                p = p.difference(mu)
                if p.geom_type == "MultiPolygon": p = max(p.geoms, key=lambda g: g.area)
                if p.area < 1.0: continue
                n["poly"] = p
            novos.append(n)
        nodes = novos
        print(f"\n{nome} - espacos marcados no desenho: " + "; ".join(f"{m['nome'] or 'SOLO'} ({'ENU' if m['kind'] == 'ENU' else 'solo'}, {m['poly'].area:.1f} m2)" for m in marks))
    cont = collections.Counter(n["name"] for n in nodes); seq = collections.Counter()
    for n in nodes:
        if cont[n["name"]] > 1: seq[n["name"]] += 1; n["name"] = f"{n['name']} {seq[n['name']]}"
    print(f"\n{nome} - divisoes detetadas:")
    for i, n in enumerate(nodes, 1): print(f"  {i:2d}  {n['name']:<18s} {n['poly'].area:6.2f} m2" + (f"   (etiqueta {n['alab']})" if n["alab"] else ""))
    ex = perg(pre + "excl", "Numeros das que NAO fazem parte da fracao e contam como EXTERIOR (varanda, terraco...), separados por virgulas; Enter se nenhuma", "")
    exi = {int(x) for x in re.findall(r"\d+", str(ex))}
    for i, n in enumerate(nodes, 1): n["num"] = i
    rooms = [n for i, n in enumerate(nodes, 1) if i not in exi]; excl = [dict(n, num=i) for i, n in enumerate(nodes, 1) if i in exi]
    foot = unary_union([f for f in F if 0.05 < f.area < 600])
    if excl: foot = foot.difference(unary_union([e['poly'] for e in excl]).buffer(0.02))
    foot = foot.buffer(0.03)
    lines = classificar(rooms, excl, marks, foot)
    wins = janelas_simbolo(E, yr, foot, rooms, marks, topo) or detetar_janelas(G, foot, rooms, topo, marks)
    for ln in lines: ln["ori"] = ori_de(ln["n"][0], ln["n"][1], topo)
    W = wall_lines(E, yr); keep = []
    ext_l = [l for l in lines if l["kind"] == "EXT"]       # paredes exteriores: 2 linhas paralelas a 0.25-0.50 m; a linha vermelha e' sempre a interior
    for r_ in runs_de([(l["p"], l["q"], l["ori"], None, l) for l in ext_l]):
        p_ = (r_["u"][0] * r_["t0"] + r_["n"][0] * r_["off"], r_["u"][1] * r_["t0"] + r_["n"][1] * r_["off"]); q_ = (r_["u"][0] * r_["t1"] + r_["n"][0] * r_["off"], r_["u"][1] * r_["t1"] + r_["n"][1] * r_["off"])
        res = par_exterior(p_, q_, r_["m"][0]["n"], W)
        if res is None: continue
        for l in r_["m"]:
            if res[0] < 0:
                l["p"] = (l["p"][0] - l["n"][0] * res[1], l["p"][1] - l["n"][1] * res[1]); l["q"] = (l["q"][0] - l["n"][0] * res[1], l["q"][1] - l["n"][1] * res[1])
            l["esp"] = res[1]; keep.append(l)
    lines = [l for l in lines if l["kind"] != "EXT"] + keep
    doors = classificar_portas(portas, rooms, excl, marks, W, topo, hp)
    for w in wins:
        for di, d in enumerate(doors):
            if d["n"][0] * w["n"][0] + d["n"][1] * w["n"][1] > 0.9 and abs((w["t0"] + w["t1"]) / 2 - (d["t0"] + d["t1"]) / 2) <= d["w"] / 2 + 0.1 and abs(w["o"] - d["o"]) <= 0.5: w["em_porta"] = di
    OB = [(a, b) for a, b in W if _dist(a, b) >= 1.0]
    return dict(nome=nome, E=E, yr=yr, pd=pd, hv=hv, hp=hp, doors=doors, OB=OB, W=W, rooms=rooms, excl=excl, marks=marks, lines=lines, wins=wins, foot=foot, avisos=avisos)

# ======================================================================================= ENU, SR, pavimentos, coberturas (perguntas)
def san(s): return re.sub(r"[^A-Z0-9]+", "_", str(s).upper().replace("Ç", "C").replace("Ã", "A").replace("Á", "A").replace("À", "A").replace("Â", "A").replace("É", "E").replace("Ê", "E").replace("Í", "I").replace("Ó", "O").replace("Ô", "O").replace("Õ", "O").replace("Ú", "U")).strip("_") or "ENU"
COMP = {"N": {"N"}, "S": {"S"}, "E": {"E"}, "O": {"O"}, "NE": {"N", "E"}, "NO": {"N", "O"}, "SE": {"S", "E"}, "SO": {"S", "O"}}
def lista_ori(txt_):
    out = []
    for t in re.split(r"[ ,;/]+", str(txt_).strip()):
        o = norm_ori(t) if t else None
        if o: out.append(o)
    return out

def listar_divisoes(pf):
    print(f"\n  {pf['nome']} - divisoes (numeros):")
    for r in pf["rooms"]: print(f"    {r['num']:2d}  {r['name']:<18s} {r['poly'].area:6.2f} m2")
    for e in pf["excl"]: print(f"    {e['num']:2d}  {e['name']:<18s} {e['poly'].area:6.2f} m2   (excluida)")

def aplicar_enu(pf, nome, loc):
    por_num = {r["num"]: i for i, r in enumerate(pf["rooms"])}; n = 0
    if loc["tipo"] == 1:
        ri = por_num.get(loc["sala"]); alvo = COMP[loc["ori"]]
        for ln in pf["lines"]:
            if ri is not None and ln["kind"] == "EXT" and ln["room"] == ri and ln["ori"] in alvo: ln["kind"] = "ENU"; ln["enu"] = nome; n += 1
    elif loc["tipo"] == 2:
        a, b = por_num.get(loc["a"]), por_num.get(loc["b"])
        for ln in pf["lines"]:
            if ln["kind"] == "ROOM" and ((ln["room"] == a and ln["ref"] == b) or (ln["room"] == b and ln["ref"] == a)): ln["kind"] = "ENU"; ln["enu"] = nome; n += 1
    else:
        ex = {i for i, e in enumerate(pf["excl"]) if e["num"] in loc["excl"]}
        for ln in pf["lines"]:
            if ln["kind"] == "EXCL" and ln["ref"] in ex: ln["kind"] = "ENU"; ln["enu"] = nome; n += 1
    return n

def situacao(chave, txt_, enus_nomes):
    t = perg(chave, f"{txt_}\n      1=solo  2=ESR  3=ENU  4=exterior", 4, "i", [1, 2, 3, 4])
    if t == 3:
        if not enus_nomes: print("      (nao definiu ENU's; usei exterior)"); return ("EXT", None)
        for i, nm in enumerate(enus_nomes, 1): print(f"        {i} = {nm}")
        i = perg(chave + "_enu", "      qual ENU (numero)", 1, "i", list(range(1, len(enus_nomes) + 1))); return ("ENU", enus_nomes[i - 1])
    return {1: ("SOLO", None), 2: ("ESR", None), 4: ("EXT", None)}[t]

ENU_ALTO = set()
def perguntas_envolvente(pisos, topo):
    enus = []
    for pf in pisos:
        for m in pf["marks"]:
            if m["kind"] == "ENU" and m["nome"] not in enus: enus.append(m["nome"])
    print("\nENU identificados no desenho:", ", ".join(enus) if enus else "nenhum")
    k = 0
    while len(enus) < 10:
        k += 1; nm = str(perg(f"enuextra_{k}", "ENU que NAO aparece na planta (existe acima e/ou abaixo) - nome (Enter se nao houver mais)", "")).strip()
        if not nm: break
        enus.append(nm)
    for nm in enus:
        if str(perg(f"enu70_{san(nm)}", f"O ENU '{nm}' e' ENU>0,7 (tau superior a 0,7)? (s/N)", "n")).lower().startswith("s"): ENU_ALTO.add(nm)
    print("\n--- Envolvente ESR ---")
    for pf in pisos:
        pk = pf["nome"].split()[-1]
        for chave, txt_, kind in (("esr", "paredes em contacto com espacos sem requisitos (ESR, ex. outra fracao): orientacoes", "ESR"),):
            o = lista_ori(perg(f"{pk}_{chave}", f"{pf['nome']} - {txt_} (Enter se nenhuma)", ""))
            for ln in pf["lines"]:
                if ln["kind"] == "EXT" and ln["ori"] in {c for x in o for c in COMP[x]} | set(o): ln["kind"] = kind
    print("\n--- Pavimentos e coberturas ---")
    for pf in pisos:
        pk = pf["nome"].split()[-1]; pf["pav"] = {}; pf["cob"] = {}
        for fam, chave, txt_ in (("pav", "abaixo", "o que existe ABAIXO do"), ("cob", "acima", "o que existe ACIMA do")):
            base = situacao(f"{pk}_{chave}", f"{pf['nome']} - {txt_} piso", enus)
            ex = {int(x) for x in re.findall(r"\d+", str(perg(f"{pk}_{chave}_ex", "   divisoes com situacao diferente (numeros; Enter se nenhuma)", "")))}
            for ri, r in enumerate(pf["rooms"]):
                pf[fam][ri] = situacao(f"{pk}_{chave}_d{r['num']}", f"   divisao {r['num']} ({r['name']})", enus) if r["num"] in ex else base

# ======================================================================================= portas, paredes paralelas, sombreamento
def _dist(a, b): return math.hypot(a[0] - b[0], a[1] - b[1])

def marcar_portas(E):
    """Porta = linha (folha) com um quarto de circulo que comeca numa das pontas. Marca a folha para nao formar divisoes."""
    L = [e for e in E if e["type"] == "LINE"]; portas = []
    for a in E:
        if a["type"] != "ARC": continue
        r = a["radius"]
        if not 0.5 <= r <= 1.5: continue
        s0, s1 = a["startAngle"], a["endAngle"]
        if abs(((s1 - s0) % (2 * math.pi)) - math.pi / 2) > 0.12: continue
        C = (a["center"]["x"], a["center"]["y"]); S = (C[0] + r * math.cos(s0), C[1] + r * math.sin(s0)); T1 = (C[0] + r * math.cos(s1), C[1] + r * math.sin(s1))
        for ln in L:
            p = (ln["startPoint"]["x"], ln["startPoint"]["y"]); q = (ln["endPoint"]["x"], ln["endPoint"]["y"])
            for h, t in ((p, q), (q, p)):
                if _dist(h, C) < 0.05 and abs(_dist(h, t) - r) < 0.08:
                    for tip, cl in ((S, T1), (T1, S)):
                        if _dist(t, tip) < 0.08:
                            ln["_porta"] = True; portas.append(dict(H=C, T=t, Cl=cl, w=r)); break
    return portas

def _fatia(P, Q, k, c):
    fp, fq = P[k] - c, Q[k] - c
    if fp < 0 and fq < 0: return None
    if fp >= 0 and fq >= 0: return P, Q
    t = fp / (fp - fq); X = (P[0] + (Q[0] - P[0]) * t, P[1] + (Q[1] - P[1]) * t)
    return (P, X) if fp >= 0 else (X, Q)

def sombreamento(M, n, OB):
    """Angulos laterais (0-90) entre a parede e a linha que parte de M (face exterior) ate ao obstaculo mais restritivo, a esq. e a dir. (vistas de fora)."""
    u = (-n[1], n[0]); res = {}
    for lado, sg in (("R", 1), ("L", -1)):
        best = (0.0, None)
        for a, b in OB:
            lb_ = math.hypot(b[0] - a[0], b[1] - a[1])
            if lb_ < 1e-6 or abs((b[0] - a[0]) * n[0] + (b[1] - a[1]) * n[1]) < 0.1 * lb_: continue      # obstaculo paralelo a fachada (em frente): nao e' lateral
            pa = (((a[0] - M[0]) * u[0] + (a[1] - M[1]) * u[1]) * sg, (a[0] - M[0]) * n[0] + (a[1] - M[1]) * n[1])
            pb = (((b[0] - M[0]) * u[0] + (b[1] - M[1]) * u[1]) * sg, (b[0] - M[0]) * n[0] + (b[1] - M[1]) * n[1])
            if pa[0] * pb[0] < 0 and (pa[1] + (pb[1] - pa[1]) * (pa[0] / (pa[0] - pb[0]))) > 0.05: continue      # obstaculo mesmo em frente (cobre o vao): nao e' lateral
            s_ = _fatia(pa, pb, 0, 0.0)
            if s_: s_ = _fatia(s_[0], s_[1], 1, 0.05)
            if not s_: continue
            for d, h in s_:
                ang = math.degrees(math.atan2(h, d))
                if ang > best[0] + 1e-6 and math.hypot(d, h) < 60: best = (ang, (M[0] + u[0] * sg * d + n[0] * h, M[1] + u[1] * sg * d + n[1] * h))
        res[lado] = best
    return res

def par_exterior(p, q, n, W):
    """Linha paralela a 0.25-0.50 m (cobrindo >= 35% do troco). Devolve (+1 se do lado n, -1 se do lado oposto; distancia) ou None."""
    L = _dist(p, q)
    if L < 1e-6: return None
    u = ((q[0] - p[0]) / L, (q[1] - p[1]) / L); cand = collections.defaultdict(list)
    for a, b in W:
        lb = _dist(a, b)
        if lb < 0.1: continue
        if abs(((b[0] - a[0]) / lb) * u[1] - ((b[1] - a[1]) / lb) * u[0]) > 0.01: continue
        da = (a[0] - p[0]) * n[0] + (a[1] - p[1]) * n[1]; db = (b[0] - p[0]) * n[0] + (b[1] - p[1]) * n[1]
        if abs(da - db) > 0.02 or not 0.25 <= abs(da) <= 0.70: continue
        t0, t1 = sorted(((a[0] - p[0]) * u[0] + (a[1] - p[1]) * u[1], (b[0] - p[0]) * u[0] + (b[1] - p[1]) * u[1])); t0 = max(t0, 0.0); t1 = min(t1, L)
        if t1 > t0: cand[(1 if da > 0 else -1, round(abs(da) / 0.02) * 0.02)].append([t0, t1])
    best = {}
    for (sg, d), iv in cand.items():
        iv.sort(); tot = 0.0; cur = None
        for a0, a1 in iv:
            if cur and a0 <= cur[1]: cur[1] = max(cur[1], a1)
            else:
                if cur: tot += cur[1] - cur[0]
                cur = [a0, a1]
        if cur: tot += cur[1] - cur[0]
        if tot >= 0.35 * L and (sg not in best or tot > best[sg][2]): best[sg] = (sg, d, tot)
    return best.get(1) or best.get(-1)

def classificar_portas(portas, rooms, excl, marks, W, topo, hp):
    out = []
    for d in portas:
        H, Cl, w = d["H"], d["Cl"], d["w"]; M = ((H[0] + Cl[0]) / 2, (H[1] + Cl[1]) / 2)
        wd = ((Cl[0] - H[0]) / w, (Cl[1] - H[1]) / w); nr = (-wd[1], wd[0])
        perto = lambda Q: any(r["poly"].distance(Point(Q)) <= 0.3 for r in rooms)
        sp = perto((M[0] + nr[0] * 0.45, M[1] + nr[1] * 0.45)); sn = perto((M[0] - nr[0] * 0.45, M[1] - nr[1] * 0.45))
        if sp == sn: continue
        n = (-nr[0], -nr[1]) if sp else nr; dest = ("EXT", None); skip = False
        for dist in (0.7, 1.1):
            Q = Point(M[0] + n[0] * dist, M[1] + n[1] * dist)
            for m in marks:
                if m["poly"].contains(Q): dest = ("ENU", m["nome"]) if m["kind"] == "ENU" else None; break
            if dest is None: skip = True; break
            if dest[0] == "ENU": break
            if any(r["poly"].contains(Q) for r in rooms): skip = True; break
        if skip: continue
        u = (-n[1], n[0]); tm = M[0] * u[0] + M[1] * u[1]; o = M[0] * n[0] + M[1] * n[1] + 0.15
        for a, b in W:                      # face exterior da parede: linha paralela mais afastada ate 0.65 m
            lb = _dist(a, b)
            if lb < 0.1 or abs(((b[0] - a[0]) / lb) * wd[1] - ((b[1] - a[1]) / lb) * wd[0]) > 0.01: continue
            dd = (a[0] - M[0]) * n[0] + (a[1] - M[1]) * n[1]
            if abs(dd - ((b[0] - M[0]) * n[0] + (b[1] - M[1]) * n[1])) < 0.02 and 0.05 <= dd <= 0.65:
                ta = (a[0] - M[0]) * u[0] + (a[1] - M[1]) * u[1]; tb = (b[0] - M[0]) * u[0] + (b[1] - M[1]) * u[1]
                if min(abs(ta), abs(tb)) < w / 2 + 3.0 and M[0] * n[0] + M[1] * n[1] + dd > o - 0.15 + 1e-9: o = M[0] * n[0] + M[1] * n[1] + dd
        room = min(rooms, key=lambda r: r["poly"].distance(Point(M)))["name"] if rooms else ""
        out.append(dict(tipo="P", ori=ori_de(n[0], n[1], topo), n=n, u=u, t0=tm - w / 2, t1=tm + w / 2, o=o, dest=dest, room=room, w=w, h=hp))
    return out

def runs_de(src):
    """Agrupa troços (a, b, ori, chave) alinhados e a menos de 0.9 m numa 'parede'. Devolve lista de dict(ori, key, t0, t1, off, u, n, L)."""
    grupos = collections.defaultdict(list)
    for it in src:
        a_, b_, o_, key = it[:4]; pay = it[4] if len(it) > 4 else None
        Lg = _dist(a_, b_)
        if Lg < 1e-6: continue
        ux, uy = (b_[0] - a_[0]) / Lg, (b_[1] - a_[1]) / Lg
        if ux < -1e-9 or (abs(ux) < 1e-9 and uy < 0): ux, uy = -ux, -uy
        n_ = (-uy, ux); t0, t1 = sorted((a_[0] * ux + a_[1] * uy, b_[0] * ux + b_[1] * uy))
        grupos[(o_, key)].append(dict(t0=t0, t1=t1, off=a_[0] * n_[0] + a_[1] * n_[1], u=(ux, uy), n=n_, L=Lg, m=[pay]))
    runs = []
    for (o_, key), ss in grupos.items():
        ss.sort(key=lambda s_: (round(s_["off"] / 0.4), s_["t0"])); cur = None
        for s_ in ss:
            if cur and abs(s_["off"] - cur["off"]) <= 0.4 and s_["t0"] - cur["t1"] <= 0.9 and abs(s_["u"][0] - cur["u"][0]) < 0.05 and abs(s_["u"][1] - cur["u"][1]) < 0.05:
                cur["t1"] = max(cur["t1"], s_["t1"]); cur["L"] += s_["L"]; cur["m"] += s_["m"]
            else:
                if cur: runs.append(cur)
                cur = dict(s_, ori=o_, key=key)
        if cur: runs.append(cur)
    return runs

# ======================================================================================= medicoes (a partir do DXF/DWG)
def area_poly(pts):
    return abs(sum(pts[i][0] * pts[(i + 1) % len(pts)][1] - pts[(i + 1) % len(pts)][0] * pts[i][1] for i in range(len(pts)))) / 2

def _xd(xdata):
    d = {}
    for it in xdata or []:
        v = it.get("value") if isinstance(it, dict) else getattr(it, "value", None)
        if isinstance(v, str) and "=" in v: k, _, val = v.partition("="); d[k] = val
    return d

def ler_desenho(path):
    """Entidades normalizadas: dict(type, layer, color, pts, closed, text, pos, xd)."""
    out = []
    if path.lower().endswith(".dxf"):
        doc = ezdxf.readfile(path)
        for e in doc.modelspace():
            t = e.dxftype(); ly = e.dxf.layer; co = e.dxf.get("color", 256)
            try: xd_ = _xd(e.get_xdata("TT"))
            except Exception: xd_ = {}
            if t == "LINE": out.append(dict(type="L", layer=ly, color=co, pts=[tuple(e.dxf.start)[:2], tuple(e.dxf.end)[:2]], closed=False, xd=xd_))
            elif t == "LWPOLYLINE": out.append(dict(type="P", layer=ly, color=co, pts=[tuple(p[:2]) for p in e.get_points()], closed=bool(e.closed), xd=xd_))
            elif t == "TEXT":
                p = e.dxf.align_point if e.dxf.halign or e.dxf.valign else e.dxf.insert
                out.append(dict(type="T", layer=ly, color=co, text=e.dxf.text.strip(), pos=(p[0], p[1]), xd=xd_))
        return out
    for e in load_entities(path):
        t = e["type"]; ly = e.get("layer", "0"); co = e.get("colorIndex", 256); xd_ = _xd(e.get("xdata"))
        if t == "LINE": out.append(dict(type="L", layer=ly, color=co, pts=[(e["startPoint"]["x"], e["startPoint"]["y"]), (e["endPoint"]["x"], e["endPoint"]["y"])], closed=False, xd=xd_))
        elif t == "LWPOLYLINE": out.append(dict(type="P", layer=ly, color=co, pts=[(v["x"], v["y"]) for v in e["vertices"]], closed=bool(e["flag"] & 512), xd=xd_))
        elif t == "POLYLINE" and e.get("vertices"): out.append(dict(type="P", layer=ly, color=co, pts=[(v["x"], v["y"]) for v in e["vertices"]], closed=bool(e.get("flag", 0) & 1), xd=xd_))
        elif t == "TEXT":
            p = e["endPoint"] if (e.get("halign") or e.get("valign")) else e["startPoint"]
            out.append(dict(type="T", layer=ly, color=co, text=e["text"].strip(), pos=(p["x"], p["y"]), xd=xd_))
    return out

def comprimento(e): return sum(math.hypot(e["pts"][i + 1][0] - e["pts"][i][0], e["pts"][i + 1][1] - e["pts"][i][1]) for i in range(len(e["pts"]) - 1)) + (math.hypot(e["pts"][0][0] - e["pts"][-1][0], e["pts"][0][1] - e["pts"][-1][1]) if e["closed"] else 0)
DEG = 180 / 3.14

def fase2():
    import xlwt
    print("\n=== MEDICOES (a partir do DXF/DWG) ===\n")
    fich = perg("f2_dwg", "Ficheiro DWG (ou DXF) a medir (arraste-o para aqui)")
    ents = ler_desenho(fich)
    cen = lambda e: (sum(p[0] for p in e["pts"]) / len(e["pts"]), sum(p[1] for p in e["pts"]) / len(e["pts"]))
    areas_pl = [e for e in ents if e["type"] == "P" and e["layer"] == "TT-Areas" and e["closed"] and len(e["pts"]) >= 3]
    if not areas_pl: raise SystemExit("Nao encontrei areas (layer TT-Areas). Use o DXF/DWG gerado pelo programa.")
    bbs = sorted([(min(p[0] for p in e["pts"]), min(p[1] for p in e["pts"]), max(p[0] for p in e["pts"]), max(p[1] for p in e["pts"])) for e in areas_pl])
    pisos = []
    for b_ in bbs:
        if pisos and b_[0] - pisos[-1]["b"][2] <= 8.0: pisos[-1]["b"] = (min(pisos[-1]["b"][0], b_[0]), min(pisos[-1]["b"][1], b_[1]), max(pisos[-1]["b"][2], b_[2]), max(pisos[-1]["b"][3], b_[3]))
        else: pisos.append(dict(b=b_))
    topo0 = perg("topo", "Orientacao da parede do TOPO do desenho (N, NE, E, SE, S, SO, O, NO)", "N", "o")
    for i, pf in enumerate(pisos, 1):
        pf["nome"] = f"PISO {RESP.get(f'p{i}_nome', i - 1)}"; pf["topo"] = topo0
        pf["pd"] = perg(f"p{i}_pd", f"{pf['nome']} - pe-direito (m)", 2.7, "f")
    def piso_de(x, y):
        for pf in pisos:
            if pf["b"][0] - 4 <= x <= pf["b"][2] + 4 and pf["b"][1] - 4 <= y <= pf["b"][3] + 4: return pf
    for pf in pisos:
        pol = [Polygon(e["pts"]).buffer(0) for e in areas_pl if piso_de(*cen(e)) is pf]
        pf["union"] = unary_union(pol); pf["segs"] = []; pf["ext"] = []; pf["enu"] = []; pf["esp"] = []
        # espacos: nome (texto nao numerico) dentro de cada poligono
        for e in areas_pl:
            if piso_de(*cen(e)) is not pf: continue
            nm = next((t["text"] for t in ents if t["type"] == "T" and (t["layer"] == "TT-Areas" or t.get("xd", {}).get("ESP") == "nome") and not re.match(r"^[\d.]+$", t["text"]) and Polygon(e["pts"]).buffer(0).contains(Point(*t["pos"]))), "")
            if nm: pf["esp"].append((nm, Polygon(e["pts"]).buffer(0).area))
        print(f"  {pf['nome']}: pe-direito {pf['pd']:.2f} m, topo = {pf['topo']}")
    def ori_seg(pf, p, q):
        Lg = math.hypot(q[0] - p[0], q[1] - p[1]) or 1.0; n = (-(q[1] - p[1]) / Lg, (q[0] - p[0]) / Lg); mx, my = (p[0] + q[0]) / 2, (p[1] + q[1]) / 2
        d1 = pf["union"].distance(Point(mx + n[0] * 0.8, my + n[1] * 0.8)); d2 = pf["union"].distance(Point(mx - n[0] * 0.8, my - n[1] * 0.8))
        if d2 > d1: n = (-n[0], -n[1])
        return ori_de(n[0], n[1], pf["topo"])
    alto = set(); solo_len = 0.0; areas = collections.defaultdict(float); grupos_pol = collections.defaultdict(list); somb = []
    for e in ents:
        if e["type"] == "T": continue
        pf = piso_de(*cen(e)); ly = e["layer"]
        if pf is None: continue
        if ly == "TT-Ext-P":
            for i in range(len(e["pts"]) - 1):
                a, b = e["pts"][i], e["pts"][i + 1]; pf["ext"].append((a, b, ori_seg(pf, a, b), None)); pf["segs"].append((a, b))
        elif ly == "TT-ENU-P":
            nm = e["xd"].get("ENU") or "ENU"
            if e["color"] == 2: alto.add(nm)
            for i in range(len(e["pts"]) - 1): pf["enu"].append((e["pts"][i], e["pts"][i + 1], ori_seg(pf, e["pts"][i], e["pts"][i + 1]), nm))
        elif ly == "TT-ESR-P":
            if e["color"] == 4: solo_len += comprimento(e) * pf["pd"]
        elif ly in ("TT-Env-Somb", "TT-Ext-P-Somb") and e["type"] == "P" and len(e["pts"]) == 2 and e["xd"].get("SIDE"):
            n = (float(e["xd"]["NX"]), float(e["xd"]["NY"])); v = (e["pts"][1][0] - e["pts"][0][0], e["pts"][1][1] - e["pts"][0][1]); u = (-n[1], n[0])
            somb.append(dict(id=e["xd"].get("ID"), lado=e["xd"]["SIDE"], s=e["pts"][0], n=n, ang=math.degrees(math.atan2(abs(v[0] * n[0] + v[1] * n[1]), abs(v[0] * u[0] + v[1] * u[1])))))
        elif e["type"] == "P" and e["closed"] and len(e["pts"]) >= 3:
            m2 = re.match(r"TT-(Ext|ENU|ESR)-(Pv|Cob)$", ly)
            if m2:
                nm = e["xd"].get("ENU") or "ENU"
                suf = "EXT" if m2.group(1) == "Ext" else ("ENU-" + nm) if m2.group(1) == "ENU" else ("SOLO" if e["color"] == 4 else "ESR")
                if m2.group(1) == "ENU" and e["color"] == 2: alto.add(nm)
                grupos_pol[("Pav" if m2.group(2) == "Pv" else "Cob", suf, pf["nome"])].append(Polygon(e["pts"]).buffer(0))
    for k, pl in grupos_pol.items():
        pl.sort(key=lambda p: -p.area); tot = 0.0
        for i, p in enumerate(pl): tot += -p.area if any(q.buffer(0.01).contains(p) for q in pl[:i]) else p.area
        areas[k] = tot
    # elementos: envidracados (E) e portas (P) a partir dos rotulos
    wins, doors = [], []
    for pf in pisos:
        T = [e for e in ents if e["type"] == "T" and e["layer"] == "TT-Env" and piso_de(*e["pos"]) is pf]
        dims = [e for e in T if re.match(r"^\d+(\.\d+)?x\d+(\.\d+)?$", e["text"])]
        for c in [e for e in T if re.match(r"^[EP]\d+$", e["text"])]:
            d = min(dims, key=lambda d: math.hypot(d["pos"][0] - c["pos"][0], d["pos"][1] - c["pos"][1]), default=None)
            if d is None: continue
            w_, h_ = [float(v) for v in d["text"].split("x")]; x_ = c["xd"]
            if x_.get("PT"): pt = tuple(float(v) for v in x_["PT"].split(","))
            else: pt = c["pos"]
            if x_.get("ORI"): ori = norm_ori(x_["ORI"]) or "N"
            else:
                from shapely.ops import nearest_points
                pnt = Point(c["pos"]); q = nearest_points(pf["union"].boundary, pnt)[0]; ori = ori_de(pnt.x - q.x, pnt.y - q.y, pf["topo"])
            dest = x_.get("DEST", "EXT"); it = dict(cod=c["text"], ori=ori, piso=pf, w=w_ / 100, h=h_ / 100, room=x_.get("ROOM", "?"), pt=pt, enu=dest[4:] if dest.startswith("ENU:") else None)
            if c["text"][0] == "E": it["area"] = it["w"] * it["h"]; it["em_porta"] = None; wins.append(it)
            else:
                it["glz"] = []
                for g_ in (x_.get("GLZ", "-") if x_.get("GLZ", "-") != "-" else "").split("|"):
                    if not g_: continue
                    cg, dm, og = g_.split(":"); gw, gh = [float(v) for v in dm.split("x")]
                    wins.append(dict(cod=cg, ori=norm_ori(og) or ori, piso=pf, w=gw / 100, h=gh / 100, area=gw * gh / 10000, room=it["room"], pt=pt, enu=it["enu"], em_porta=c["text"])); it["glz"].append(wins[-1])
                it["bruta"] = it["w"] * it["h"]; it["liq"] = max(0.0, it["bruta"] - sum(g["area"] for g in it["glz"])); doors.append(it)
    wins.sort(key=lambda w: int(w["cod"][1:])); doors.sort(key=lambda d: int(d["cod"][1:]))
    print(f"\n  {len(wins)} envidracados e {len(doors)} portas lidos.")
    # sombreamento lateral por elemento / parede
    if os.environ.get("DBG"): print("SOMB", [(s["id"], s["lado"], round(s["ang"],1)) for s in somb])
    def lat(id_):
        r = {s["lado"]: s["ang"] for s in somb if s["id"] == id_}; return r.get("L", 0.0), r.get("R", 0.0)
    # perguntas: palas horizontais
    est = lambda s: s
    def atrib(it, runs, tol=0.9):
        c = [(abs(it["pt"][0] * r["n"][0] + it["pt"][1] * r["n"][1] - r["off"]), i) for i, r in enumerate(runs) if (r.get("ori") == it["ori"] or r.get("key")) and r["t0"] - 0.3 <= it["pt"][0] * r["u"][0] + it["pt"][1] * r["u"][1] <= r["t1"] + 0.3]
        c = [x for x in c if x[0] <= tol]
        return min(c)[1] if c else None
    runs_all = []
    for pf in pisos:
        runs = runs_de(pf["ext"]); cx, cy = pf["union"].centroid.x, pf["union"].centroid.y
        for r_ in runs:
            tm = (r_["t0"] + r_["t1"]) / 2; r_["mid"] = (r_["u"][0] * tm + r_["n"][0] * r_["off"], r_["u"][1] * tm + r_["n"][1] * r_["off"])
            r_["ang"] = math.degrees(math.atan2(r_["mid"][0] - cx, r_["mid"][1] - cy)) % 360
        pf["runs"] = sorted(runs, key=lambda r_: (r_["ang"] + 45) % 360); runs_all += pf["runs"]
    for pf in pisos:
        for k, r_ in enumerate(pf["runs"], 1):
            n_ = r_["n"]
            if pf["union"].contains(Point(r_["mid"][0] + n_[0] * 0.2, r_["mid"][1] + n_[1] * 0.2)): n_ = (-n_[0], -n_[1])
            r_["nout"] = n_
            r_["gross"] = r_["L"] * pf["pd"]
            r_["aber"] = sum(w["area"] for w in wins if w["piso"] is pf and w["em_porta"] is None and w["enu"] is None and atrib(w, pf["runs"]) == k - 1) + sum(d["bruta"] for d in doors if d["piso"] is pf and d["enu"] is None and atrib(d, pf["runs"]) == k - 1)
            ss = [s for s in somb if s["id"] == "W" and s["n"][0] * n_[0] + s["n"][1] * n_[1] > 0.9 and abs(s["s"][0] * r_["n"][0] + s["s"][1] * r_["n"][1] - r_["off"]) <= 1.0 and r_["t0"] - 0.5 <= s["s"][0] * r_["u"][0] + s["s"][1] * r_["u"][1] <= r_["t1"] + 0.5]
            tmid = (r_["t0"] + r_["t1"]) / 2
            def melhor(lado):
                c_ = [s for s in ss if s["lado"] == lado]
                return min(c_, key=lambda s: abs(s["s"][0] * r_["u"][0] + s["s"][1] * r_["u"][1] - tmid))["ang"] if c_ else 0.0
            r_["L_"], r_["R_"] = melhor("L"), melhor("R")
            r_["pala"] = perg(f"f2_pw_{pf['nome'].split()[-1]}_{k}", f"{pf['nome']} - parede {k} ({r_['ori']}, {r_['gross']:.2f} m2) - comprimento da pala horizontal (m)", 0.0, "f")
            r_["horiz"] = r_["pala"] / (pf["pd"] / 2) * DEG
    wext = [w for w in wins if w["enu"] is None]
    for w in wext:
        w["pala"] = perg(f"f2_pj_{w['cod']}", f"{w['cod']} ({w['room']}, {w['ori']}, {w['w'] * 100:.0f}x{w['h'] * 100:.0f}) - comprimento da pala horizontal (m)", 0.0, "f")
        w["horiz"] = w["pala"] / ((w["piso"]["pd"] - w["h"]) + w["h"] / 2) * DEG
    solo_pisos = sorted({k[2] for k in areas if k[0] == "Pav" and k[1] == "SOLO"}); terreo = {}
    for nome in solo_pisos: terreo[nome] = str(perg(f"f2_solo_{nome.split()[-1]}", f"{nome} - pavimento em contacto com o terreno e: T=terreo ou E=enterrado", "T")).upper().startswith("T")
    est_ = str(perg("f2_estore", "Quais os envidracados com caixa de estore? Codigos separados por virgulas ou 'todos'", "todos")).upper()
    sel = [w for w in wext if est_.startswith("T") or w["cod"] in re.findall(r"E\d+", est_)]
    cxe = sum(w["w"] + 0.30 for w in sel); caix = sum(2 * (w["w"] + w["h"]) for w in wext)
    tot_2pv = 0.0; det_2pv = []
    for pf in pisos:
        pts = collections.defaultdict(list)
        for a, b in pf["segs"]:
            Lg = math.hypot(b[0] - a[0], b[1] - a[1])
            if Lg < 1e-6: continue
            pts[(round(a[0] / 0.05), round(a[1] / 0.05))].append(((b[0] - a[0]) / Lg, (b[1] - a[1]) / Lg)); pts[(round(b[0] / 0.05), round(b[1] / 0.05))].append(((a[0] - b[0]) / Lg, (a[1] - b[1]) / Lg))
        nc = sum(1 for k, v in pts.items() if len(v) >= 2 and any(abs(v[i][0] * v[j][1] - v[i][1] * v[j][0]) > 0.3 for i in range(len(v)) for j in range(i + 1, len(v))))
        det_2pv.append((pf["nome"], nc, pf["pd"])); tot_2pv += nc * pf["pd"]
    # ---------------------------------------------------------------- Excel
    wb = xlwt.Workbook(encoding="utf-8"); ws = wb.add_sheet("Medicoes"); linha = [1]
    st_t = xlwt.easyxf("font: bold on, height 240"); st_c = xlwt.easyxf("font: bold on; pattern: pattern solid, fore_colour gray25; alignment: wrap on, vert top")
    st_n = xlwt.easyxf("", "0.00")
    def sec(titulo, cab, linhas):
        linha[0] += 1; ws.write(linha[0] - 1, 0, titulo, st_t); linha[0] += 1
        for j, c in enumerate(cab):
            ws.write(linha[0] - 1, j, c, st_c)
        for r in linhas:
            linha[0] += 1
            for j, v in enumerate(r):
                if isinstance(v, float): ws.write(linha[0] - 1, j, round(v, 2), st_n)
                else: ws.write(linha[0] - 1, j, v)
        linha[0] += 1
    nm_enu = lambda n: f"{n} (ENU>0,7)" if n in alto else n
    multi = len(pisos) > 1
    sec("Espacos e pe-direito", ["Espaco", "Area (m2)", "Pe-direito (m)"], [[(f"{pf['nome']} - " if multi else "") + n, float(a_), float(pf["pd"])] for pf in pisos for n, a_ in pf["esp"]])
    sec("Paredes exteriores (clockwise a partir do topo do desenho)", ["Orientacao", "Area da parede sem deducoes (m2)", "Area de envidracados + portas (m2)", "Angulo de sombreamento horizontal (graus)", "Angulo de sombreamento a esquerda (graus)", "Angulo de sombreamento a direita (graus)"],
        [[r_["ori"], r_["gross"], r_["aber"], r_["horiz"], r_["L_"], r_["R_"]] for pf in pisos for r_ in pf["runs"]])
    sec("Envidracados exteriores", ["Divisao / espaco", "Orientacao", "Area do envidracado (m2)", "Angulo de sombreamento horizontal (graus)", "Angulo de sombreamento a esquerda (graus)", "Angulo de sombreamento a direita (graus)"],
        [[w["room"], w["ori"], w["area"], w["horiz"], *lat(w["cod"] if w["em_porta"] is None else w["em_porta"])] for pf in pisos for w in wext if w["piso"] is pf])
    sec("Portas exteriores", ["Orientacao", "Area da porta, sem envidracado (m2)", "Angulo de sombreamento a esquerda (graus)", "Angulo de sombreamento a direita (graus)"],
        [[d["ori"], d["liq"], *lat(d["cod"])] for pf in pisos for d in doors if d["piso"] is pf and d["enu"] is None])
    cob = lambda fam, suf: sum(v for k, v in areas.items() if k[0] == fam and k[1] == suf)
    sec("Coberturas e pavimentos exteriores", ["Item", "Area (m2)"], [["Coberturas exteriores", cob("Cob", "EXT")], ["Pavimentos exteriores", cob("Pav", "EXT")]])
    # ENU
    rows_w = []
    for pf in pisos:
        rs = runs_de(pf["enu"])
        for i, r_ in enumerate(rs):
            sel_ = lambda it: it["piso"] is pf and it["enu"] == r_["key"] and atrib(dict(it, ori=None), [dict(x, ori=None) for x in rs], 0.6) == i
            aber = sum(w["area"] for w in wins if w["em_porta"] is None and sel_(w)) + sum(d["bruta"] for d in doors if sel_(d))
            rows_w.append([nm_enu(r_["key"]), r_["L"] * pf["pd"], aber])
    sec("Paredes para ENU", ["Espaco ENU", "Area da parede sem deducoes (m2)", "Area porta/envidracado (m2)"], rows_w)
    sec("Portas para ENU", ["Espaco ENU", "Area da porta, sem envidracado (m2)", "Area do envidracado (m2)"], [[nm_enu(d["enu"]), d["liq"], sum(g["area"] for g in d["glz"])] for d in doors if d["enu"]])
    enus = sorted({k[1][4:] for k in areas if k[1].startswith("ENU-")})
    sec("Pavimentos para ENU", ["Espaco ENU", "Area de pavimento (m2)"], [[nm_enu(n), v] for (fam, suf, pn), v in sorted(areas.items(), key=lambda kv: kv[0][2]) if fam == "Pav" and suf.startswith("ENU-") for n in [suf[4:]]])
    sec("Coberturas para ENU", ["Espaco ENU", "Area de cobertura (m2)"], [[nm_enu(n), v] for (fam, suf, pn), v in sorted(areas.items(), key=lambda kv: kv[0][2]) if fam == "Cob" and suf.startswith("ENU-") for n in [suf[4:]]])
    sec("Envidracados para ENU", ["Espaco ENU", "Area do envidracado (m2)"], [[nm_enu(w["enu"]), w["area"]] for w in wins if w["enu"]])
    sol = {k[2]: v for k, v in areas.items() if k[0] == "Pav" and k[1] == "SOLO"}
    sec("Terreno", ["Item", "Valor"], [["Pavimento terreo (m2)", sum(v for p, v in sol.items() if terreo.get(p))], ["Pavimento enterrado (m2)", sum(v for p, v in sol.items() if not terreo.get(p))], ["Parede enterrada (m2)", solo_len]])
    sec("PTL's", ["Item", "Valor"], [["2PV (m)", tot_2pv], ["Caix (m)", caix], ["CxEst (m)", cxe]])
    ws.col(0).width = 34 * 256
    for c_ in range(1, 6): ws.col(c_).width = 24 * 256
    sal = perg("f2_saida", "Nome do ficheiro Excel a criar", "Medicoes.xls"); sal = sal if sal.lower().endswith(".xls") else os.path.splitext(sal)[0] + ".xls"; wb.save(sal); guardar()
    print(f"\nExcel criado: {os.path.abspath(sal)}")
    for pf in pisos:
        for k, r_ in enumerate(pf["runs"], 1): print(f"   {pf['nome']} parede {k}: {r_['ori']} {r_['gross']:.2f} m2, vaos {r_['aber']:.2f}, ang {r_['horiz']:.1f}/{r_['L_']:.1f}/{r_['R_']:.1f}")

# ======================================================================================= desenho (fase 1)
COR_ORI = 1
def preparar_dxf():
    doc = ezdxf.new("R2010", setup=True); doc.header["$INSUNITS"] = 6; doc.appids.add("TT"); return doc, doc.modelspace()

def layer(doc, nome, cor):
    if nome not in doc.layers: doc.layers.add(nome, color=cor)
    return nome

def xd(ent, **kv):
    ent.set_xdata("TT", [(1000, f"{k}={v}") for k, v in kv.items()])

def cor_enu(nome): return 2 if nome in ENU_ALTO else 5

def desenhar_piso_a(doc, msp, pf, dx, dy, topo):
    S = lambda p: (p[0] + dx, p[1] + dy)
    bx0, by0, bx1, by1 = pf["bounds"]
    Ein = []
    for e in pf["E"]:
        xy = pontos_ent(e)
        if xy and bx0 - 3 <= xy[0] <= bx1 + 3 and by0 - 3 <= xy[1] <= by1 + 3: Ein.append(e)
    add_base(msp, Ein, dx, dy)
    la = layer(doc, "TT-Areas", 6)
    for r in pf["rooms"]:
        poly = r["poly"]
        for ring in [poly.exterior] + list(poly.interiors): msp.add_lwpolyline([S(c) for c in list(ring.coords)[:-1]], close=True, dxfattribs={"layer": la, "color": 6})
        c = poly.centroid if poly.contains(poly.centroid) else poly.representative_point()
        xd(txt(msp, f"{poly.area:.2f}", c.x + dx, c.y + dy - 0.25, 0.18, la, 6), ESP="area"); xd(txt(msp, r["name"], c.x + dx, c.y + dy - 0.55, 0.14, "0", 7), ESP="nome")
    for ln in pf["lines"]:
        k = ln["kind"]
        if k == "EXT": lay, col, kv = layer(doc, "TT-Ext-P", 1), 1, {}
        elif k == "ENU": lay, col, kv = layer(doc, "TT-ENU-P", 5), cor_enu(ln["enu"]), {"ENU": ln["enu"]}
        elif k == "ESR": lay, col, kv = layer(doc, "TT-ESR-P", 84), 84, {}
        elif k == "SOLO": lay, col, kv = layer(doc, "TT-ESR-P", 84), 4, {}
        else: continue
        pl = msp.add_lwpolyline([S(ln["p"]), S(ln["q"])], dxfattribs={"layer": lay, "color": col, "lineweight": 50})
        if kv: xd(pl, **kv)
    for fam, tab, sfx, ang in (("Pav", pf.get("pav", {}), "Pv", "quad"), ("Cob", pf.get("cob", {}), "Cob", "obl")):
        for ri, (tipo, enu) in tab.items():
            poly = pf["rooms"][ri]["poly"]
            base, col = {"SOLO": ("ESR", 4), "ESR": ("ESR", 84), "EXT": ("Ext", 1), "ENU": ("ENU", cor_enu(enu))}[tipo]
            lay = layer(doc, f"TT-{base}-{sfx}", {"ESR": 84, "Ext": 1, "ENU": 5}[base]); h = msp.add_hatch(color=col, dxfattribs={"layer": lay})
            for ring in [poly.exterior] + list(poly.interiors):
                pts = [S(c) for c in list(ring.coords)[:-1]]
                pl = msp.add_lwpolyline(pts, close=True, dxfattribs={"layer": lay, "color": col}); h.paths.add_polyline_path(pts, is_closed=True)
                if enu: xd(pl, ENU=enu)
            h.set_pattern_fill("NET" if ang == "quad" else "OBL", color=col, scale=1.0, definition=quad(0.2) if ang == "quad" else obl(0.2))
            if enu: xd(h, ENU=enu)
            c = poly.centroid if poly.contains(poly.centroid) else poly.representative_point()
            txt(msp, f"{poly.area:.2f}", c.x + dx, c.y + dy + (0.1 if fam == "Pav" else 0.45), 0.18, lay, col)
    lw = layer(doc, "TT-Env", 5); ls = layer(doc, "TT-Env-Somb", 8); lps = layer(doc, "TT-Ext-P-Somb", 8)
    P = lambda w, t_, o_: (w["u"][0] * t_ + w["n"][0] * o_ + dx, w["u"][1] * t_ + w["n"][1] * o_ + dy)
    def rotulo(w, linhas, **kv):
        tm = (w["t0"] + w["t1"]) / 2; bx, by = P(w, tm, w["o"]); n = w["n"]; k = len(linhas)
        if abs(n[1]) >= abs(n[0]):
            xt = bx; ys = [by + 0.48 + 0.2 * (k - 1 - i) - 0.0 for i in range(k)] if n[1] > 0 else [by - 0.30 - 0.2 * i for i in range(k)]
            if n[1] > 0: ys = [by + 0.28 + 0.2 * (k - 1 - i) for i in range(k)]
        else: xt = bx + n[0] * 0.7; ys = [by + 0.1 - 0.2 * i for i in range(k)]
        for i, l_ in enumerate(linhas):
            e_ = txt(msp, l_, xt, ys[i], 0.14, lw, 5)
            if i == 0 and kv: xd(e_, **kv)
    def somb(w, ident):
        tm = (w["t0"] + w["t1"]) / 2; M = (w["u"][0] * tm + w["n"][0] * w["o"], w["u"][1] * tm + w["n"][1] * w["o"])
        for lado, (ang, pt) in sombreamento(M, w["n"], pf["OB"]).items():
            if ang > 0 and pt:
                pl = msp.add_lwpolyline([(M[0] + dx, M[1] + dy), (pt[0] + dx, pt[1] + dy)], dxfattribs={"layer": ls, "color": 8}); xd(pl, ID=ident, SIDE=lado, NX=round(w["n"][0], 4), NY=round(w["n"][1], 4))
    for w in pf["wins"]:
        if w.get("em_porta") is not None: continue
        tm = (w["t0"] + w["t1"]) / 2; pt = P(w, tm, w["o"]); dim = f"{round((w['t1'] - w['t0']) * 100)}x{round(pf['hv'] * 100)}"
        dst = "EXT" if w["dest"][0] == "EXT" else "ENU:" + w["dest"][1]
        rotulo(w, [w["code"], dim], ORI=w["ori"], PT=f"{pt[0]:.3f},{pt[1]:.3f}", DEST=dst, ROOM=w["room"], TIPO="E")
        if w["dest"][0] == "EXT": somb(w, w["code"])
    for d in pf["doors"]:
        tm = (d["t0"] + d["t1"]) / 2; pt = P(d, tm, d["o"]); dst = "EXT" if d["dest"][0] == "EXT" else "ENU:" + d["dest"][1]
        gl = [w for w in pf["wins"] if w.get("em_porta") is not None and pf["doors"][w["em_porta"]] is d]
        linhas = [d["code"], f"{round(d['w'] * 100)}x{round(d['h'] * 100)}"] + [f"{w['code']} {round((w['t1'] - w['t0']) * 100)}x{round(pf['hv'] * 100)}" for w in gl]
        gz = "|".join(f"{w['code']}:{round((w['t1'] - w['t0']) * 100)}x{round(pf['hv'] * 100)}:{w['ori']}" for w in gl)
        rotulo(d, linhas, ORI=d["ori"], PT=f"{pt[0]:.3f},{pt[1]:.3f}", DEST=dst, ROOM=d["room"], TIPO="P", GLZ=gz or "-")
        if d["dest"][0] == "EXT": somb(d, d["code"])
    # sombreamento das paredes exteriores (um par de linhas por troco / parede)
    uni = unary_union([r["poly"] for r in pf["rooms"]]); esps = sorted(l["esp"] for l in pf["lines"] if l["kind"] == "EXT" and "esp" in l)
    esp_m = esps[len(esps) // 2] if esps else 0.3
    for r_ in runs_de([(l["p"], l["q"], l["ori"], None) for l in pf["lines"] if l["kind"] == "EXT"]):
        tm = (r_["t0"] + r_["t1"]) / 2; M0 = (r_["u"][0] * tm + r_["n"][0] * r_["off"], r_["u"][1] * tm + r_["n"][1] * r_["off"]); n = r_["n"]
        if uni.contains(Point(M0[0] + n[0] * 0.2, M0[1] + n[1] * 0.2)): n = (-n[0], -n[1])
        M = (M0[0] + n[0] * esp_m, M0[1] + n[1] * esp_m)
        for lado, (ang, pt) in sombreamento(M, n, pf["OB"]).items():
            if ang > 0 and pt:
                pl = msp.add_lwpolyline([(M[0] + dx, M[1] + dy), (pt[0] + dx, pt[1] + dy)], dxfattribs={"layer": lps, "color": 8}); xd(pl, ID="W", SIDE=lado, NX=round(n[0], 4), NY=round(n[1], 4))

def fase1():
    print("\n=== FASE 1 - gerar o DXF de trabalho ===\n")
    topo = perg("topo", "Orientacao da parede do TOPO do desenho (N, NE, E, SE, S, SO, O, NO)", "N", "o")
    n = perg("n_pisos", "Quantos pisos tem o edificio (1 a 3)", 1, "i", [1, 2, 3])
    pisos = [ler_piso(k, n, topo) for k in range(1, n + 1)]
    for pf in pisos:
        v_ = contornos_vermelhos(pf["E"], (-1e9, 1e9))
        print(f"  {pf['nome']}: " + (f"{len(v_)} contorno(s) vermelho(s) do utilizador usados como limite das paredes exteriores" if v_ else "sem contorno vermelho - contorno deduzido automaticamente das paredes de 2 linhas (marque uma polilinha vermelha fechada pelo exterior para maior fiabilidade)"))
    perguntas_envolvente(pisos, topo)
    doc, msp = preparar_dxf(); cursor = 0.0; cod = 0; pcod = 0; avisos = []
    for pf in pisos:
        b = unary_union([r["poly"] for r in pf["rooms"]] + [e["poly"] for e in pf["excl"]]).bounds; pf["bounds"] = b
        pf["wins"].sort(key=lambda w: (RING.index(w["ori"]), w["t0"]))
        for w in pf["wins"]: cod += 1; w["code"] = f"E{cod}"
        pf["doors"].sort(key=lambda d: (RING.index(d["ori"]), d["t0"]))
        for d in pf["doors"]: pcod += 1; d["code"] = f"P{pcod}"
        dx, dy = cursor - b[0] + 1.5, -b[1]; pf["dx"], pf["dy"] = dx, dy
        desenhar_piso_a(doc, msp, pf, dx, dy, topo); cursor += (b[2] - b[0]) + 14.0; avisos += pf["avisos"]
    saida = perg("saida", "Nome do ficheiro DXF a criar", "Plantas.dxf")
    doc.saveas(saida); guardar(); RESP["f2_dwg"] = saida
    print(f"\nDXF criado: {os.path.abspath(saida)}")
    if len(pisos) > 1 or os.environ.get("TT_FORCE_SEP"):
        # um DXF por piso, nas coordenadas originais do DWG (para sobrepor ao desenho do piso)
        base_, ext_ = os.path.splitext(saida)
        for pf in pisos:
            d2, m2 = preparar_dxf(); desenhar_piso_a(d2, m2, pf, 0.0, 0.0, topo)
            nm_ = re.sub(r"[^0-9A-Za-z_-]+", "_", str(pf["nome"])).strip("_") or "piso"
            fp = f"{base_}_{nm_}{ext_ or '.dxf'}"; d2.saveas(fp); print(f"DXF do {pf['nome']}: {os.path.abspath(fp)}")
    for pf in pisos:
        ext = sum(math.hypot(l['q'][0] - l['p'][0], l['q'][1] - l['p'][1]) for l in pf['lines'] if l['kind'] == 'EXT')
        print(f"  {pf['nome']}: {len(pf['rooms'])} divisoes, {ext:.1f} m de parede exterior, {len(pf['wins'])} envidracados, {len(pf['doors'])} portas")
    for a in avisos: print("  AVISO:", a)
    return pisos

def main():
    args = sys.argv[1:]
    global RESP_PATH
    if "--respostas" in args:
        RESP_PATH = args[args.index("--respostas") + 1]
        if os.path.exists(RESP_PATH): RESP.update(json.load(open(RESP_PATH, encoding="utf-8")))
    elif os.path.exists(RESP_PATH):
        r = input("Encontrei respostas anteriores (respostas.json). Reutiliza-las? (S/n) [S]: ").strip().lower()
        if r in ("", "s", "sim"): RESP.update(json.load(open(RESP_PATH, encoding="utf-8")))
    try:
        fase = RESP.get("fase") or input("1 = gerar o DXF e as medicoes   |   2 = so medicoes de um DXF/DWG ja editado   [1]: ").strip() or "1"
        if str(fase) == "2": fase2()
        else:
            fase1(); print("\nO DXF ja esta criado (abra-o para ver os codigos E1, E2... dos envidracados). Perguntas para as medicoes:")
            fase2()
    except SystemExit as e:
        print(e)
    except Exception:
        import traceback; traceback.print_exc()
    if FROZEN and "--respostas" not in args: input("\nPrima Enter para fechar...")

if __name__ == "__main__": main()
