#!/usr/bin/env python3
"""Writes petersen-configuration.svg and two-orthogonal-pentagons.svg: the two minimizers for 10 points on
the three-sphere.

    python3 Visualization/make_svg.py

Each picture is an animated SVG without scripts. It shows a configuration of `Showcase.lean` in a
stereographic projection of the three-sphere to three-dimensional space, in which a great circle becomes a
circle. The image rotates about a vertical axis, and the centre of the projection is chosen such that a
rotation of 180 degrees about this axis maps the image to itself. So the animation only stores a turn of
180 degrees and repeats it. Between the stored positions the browser interpolates.

Two orthogonal pentagons, the configuration `Q`. Two orthogonal great circles become two linked circles. The
centre of the projection is the point `(cos α, sin α, cos β, sin β) / √2`, which has the same distance from
the great circles of the two pentagons. Then the two circles have the radius √2, their centres are the points
`(0, 0, ±1)`, and they lie in two orthogonal planes through the vertical axis. The rotation of 180 degrees
about this axis maps the picture to itself if `α` and `β` are multiples of π/5, that is, if the centre lies
for each pentagon in the direction of a vertex or of the middle of a side.

The projection enlarges the part of a circle near its centre, so the points of a circle are not evenly
spaced in the picture. With `α = π/5` the centre lies in the direction of the middle of a side of the first
pentagon, and with `β = 0` in the direction of a vertex of the second. Then the points lie on all parts of
both circles: two vertices of the first pentagon near the widest place of their circle, two near its lower
end and one at this end; one vertex of the second pentagon at the far end of its circle, two above its widest
place and two near the other end. There are four choices with the symmetry above. In the two of them that
take a vertex of one pentagon and the middle of a side of the other, the points cover each other least
during a turn: two of them touch in the picture for 31 percent of the time, against 57 and 59 percent for the
two other choices. These two are mirror images of each other, and the picture shows the one with a vertex at
its lowest place. The legend draws the two pentagons flat and in the same position: the upper side of the
first and the lower vertex of the second are the parts that the projection enlarges.

The Petersen configuration, the configuration `P`. The picture also shows the arcs of great circles between
the 30 pairs of nearest neighbours. The centre of the projection is the point opposite to the vertex 4 of the
simplex. Its distance from the points of `P` is 65.9 or 127.8 degrees, and its distance from the arcs is at
least 57.7 degrees, so the picture is bounded: it lies in the ball of the radius √(2/5) + √(7/5) = 1.82 about
the origin. The symmetries of `P` that fix the centre are the permutations of the vertices 0, 1, 2, 3 of the
simplex, and they act on the picture as the symmetries of a regular tetrahedron. The six points of the edges
without the vertex 4 become the vertices of a regular octahedron, at the distance (1 + √6) / √5 = 1.54 from
the origin on the three axes of the coordinates. The four points of the edges at the vertex 4 become the
vertices of a regular tetrahedron inside it, at the distance (2 √2 - √3) / √5 = 0.49. The 30 arcs become arcs
of circles: 12 edges of the octahedron, of the radius √(7/5) and the angle 134 degrees, 6 edges of the
tetrahedron and 12 arcs from the tetrahedron to the octahedron, of the radius √(14/5) and the angles 28 and
47 degrees. Each arc is drawn as one cubic curve, which leaves it by less than a third of a unit of the
picture.

The vertical axis passes through the points 03 and 12, two opposite vertices of the octahedron. The rotation
of 180 degrees about it belongs to the symmetry of `P` that exchanges the vertices 0 and 3 and the vertices 1
and 2 of the simplex. The camera stands 25 degrees above the horizon, against 13 degrees in the other
picture. At 13 degrees two points would touch in the picture for 34 percent of the time. Between 21 and 32
degrees no two points touch, and near 25 degrees the gap between them is widest. For this camera the order of
drawing does not have to change during the turn: where an arc passes a point or crosses another arc in the
picture, and where two arcs leave a common end side by side, the one behind is drawn first, and every arc is
drawn before its two ends. Three pairs of arcs meet in both orders, so one arc of each pair is drawn twice,
and each copy is visible for a part of the turn. The program computes this order and fails if there is none.

The legend draws the Petersen graph on the ten points. The point of the edge `i j` of the simplex has the
label `ij`, and a line joins two points if their edges have no common vertex. These are the 15 pairs with the
inner product -2/3; the arcs of the picture are the 30 other pairs, with the inner product 1/6. The green
points are those of the four edges at the vertex 4.

The program uses the standard library of Python only.
"""
import math
import os
import re
import sys
import xml.dom.minidom


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


# ---- the two configurations -----------------------------------------------------------------------
S5 = math.sqrt(5)
SIMPLEX = [(1.0, 1.0, 1.0, -1 / S5), (1.0, -1.0, -1.0, -1 / S5), (-1.0, 1.0, -1.0, -1 / S5),
           (-1.0, -1.0, 1.0, -1 / S5), (0.0, 0.0, 0.0, 4 / S5)]
EDGES = [(i, j) for i in range(5) for j in range(i + 1, 5)]      # 01, 02, 03, 04, 12, 13, 14, 23, 24, 34


def edge_point(i, j):
    """The point of the unit sphere in the direction of the midpoint of the edge `i j` of the simplex."""
    s = [a + b for a, b in zip(SIMPLEX[i], SIMPLEX[j])]
    return tuple(a / math.sqrt(dot(s, s)) for a in s)


P = [edge_point(i, j) for i, j in EDGES]
Q = ([(math.cos(2 * math.pi * k / 5), math.sin(2 * math.pi * k / 5), 0.0, 0.0) for k in range(5)]
     + [(0.0, 0.0, math.cos(2 * math.pi * k / 5), math.sin(2 * math.pi * k / 5)) for k in range(5, 10)])
N = 10
ENERGY = "45/2"
PAIRS = [(a, b) for a in range(N) for b in range(a + 1, N)]
# two points of P are nearest neighbours if their edges have a common vertex; the other pairs are the edges
# of the Petersen graph
ARCS = [(a, b) for a, b in PAIRS if set(EDGES[a]) & set(EDGES[b])]
PETERSEN = [(a, b) for a, b in PAIRS if not set(EDGES[a]) & set(EDGES[b])]

for X in (P, Q):
    energy = sum(1 / sum((x - y) ** 2 for x, y in zip(X[a], X[b])) for a, b in PAIRS)
    assert abs(energy - 45 / 2) < 1e-12 and all(abs(dot(p, p) - 1) < 1e-12 for p in X)
assert len(ARCS) == 30 and all(abs(dot(P[a], P[b]) - 1 / 6) < 1e-12 for a, b in ARCS)
assert len(PETERSEN) == 15 and all(abs(dot(P[a], P[b]) + 2 / 3) < 1e-12 for a, b in PETERSEN)
# the inner products of Q: cos 144 degrees and cos 72 degrees within a pentagon, 0 between the two pentagons
assert all(abs(x - y) < 1e-12 for x, y in zip(sorted(dot(Q[a], Q[b]) for a, b in PAIRS),
                                              [math.cos(0.8 * math.pi)] * 10 + [0.0] * 25 + [math.cos(0.4 * math.pi)] * 10))


def stereo(p, pole, basis):
    """The image of a point of the three-sphere under the stereographic projection with the centre `pole`, in
    the coordinates of an orthonormal basis of the hyperplane orthogonal to `pole`."""
    s = 1 - dot(p, pole)
    return tuple(dot(p, w) / s for w in basis)


# ---- both pictures --------------------------------------------------------------------------------
W, HEIGHT = 840, 440
CX, CY = 226, 212                        # the place of the origin in the picture
STEPS = 36                               # stored positions per 180 degrees: every 5 degrees
START = math.radians(22.5)               # the rotation of the first picture
BALL = 7.4                               # the radius of a point in the picture
DUR = 24                                 # the time of a turn of 180 degrees, in seconds
KAPPA = 4 / 3 * (math.sqrt(2) - 1)       # the control points of a quarter of a circle
TX = 462                                 # the left edge of the text

PAGE, INK, INK2, MUTED = "#f9f9f7", "#0b0b0b", "#52514e", "#6f6e69"
BLUE, GREEN = "#2a78d6", "#149a6b"
HAZE = "#e7e8ea"                         # the colour towards which the far side fades
COLOR = (BLUE, GREEN)
GRAD = ("b", "g")
THETAS = [START + j * math.pi / STEPS for j in range(STEPS + 1)]
BEGIN = ""                               # set by the option --at: the pictures at a later time


def screen(view, right, depth, height):
    """The place in the picture of a point; the projection has no perspective. A view is the pair of the
    length of a unit in the picture and the elevation of the camera."""
    unit, elev = view
    return CX + unit * right, CY - unit * (height * math.cos(elev) - depth * math.sin(elev))


def num(x, digits=1):
    s = f"{x:.{digits}f}"
    if "." in s:
        s = s.rstrip("0").rstrip(".")
    return "0" if s in ("-0", "") else s


def mix(color, other, t):
    a = [int(color[i:i + 2], 16) for i in (1, 3, 5)]
    b = [int(other[i:i + 2], 16) for i in (1, 3, 5)]
    return "#" + "".join(f"{round(x + (y - x) * t):02x}" for x, y in zip(a, b))


def animation(tag, attr, values, extra=""):
    return (f'<{tag} attributeName="{attr}"{extra} dur="{DUR}s"{BEGIN} repeatCount="indefinite" '
            f'values="{";".join(values)}"/>')


def switched(inner, shown):
    """A group that is visible while `shown(theta)` holds. This is asked at the stored positions, and a change
    takes place in the middle between two of them."""
    states = [shown(th) for th in THETAS]
    if not any(states):
        return ""
    if all(states):
        return f"<g>{inner}</g>"
    times, values = ["0"], ["1" if states[0] else "0"]
    for j in range(STEPS):
        if states[j + 1] != states[j]:
            times.append(num((2 * j + 1) / (2 * STEPS), 4))
            values.append("1" if states[j + 1] else "0")
    return (f'<g opacity="{values[0]}">'
            + animation("animate", "opacity", values, f' calcMode="discrete" keyTimes="{";".join(times)}"')
            + inner + "</g>")


def moving_point(places, grad):
    """A point at the places (x, y, depth) of the stored positions: a pale copy, and over it a copy in full
    colour that fades with the depth. The depth is positive on the side of the camera and at most 1."""
    pos = [f"{num(x)} {num(y)}" for x, y, _ in places]
    rad = [num(BALL * (1 + 0.09 * d), 2) for _, _, d in places]
    near = [num(min(1.0, max(0.0, 0.5 + 0.62 * d)), 2) for _, _, d in places]
    r = animation("animate", "r", rad)
    return (f'<g transform="translate({pos[0]})">'
            + animation("animateTransform", "transform", pos, ' type="translate"')
            + f'<circle r="{rad[0]}" fill="url(#{grad}f)">{r}</circle>'
            + f'<circle r="{rad[0]}" fill="url(#{grad})" opacity="{near[0]}">{r}'
            + animation("animate", "opacity", near) + "</circle></g>")


def fixed_point(x, y, grad):
    """A point on the axis does not move, and its depth is zero."""
    at = f'cx="{num(x)}" cy="{num(y)}" r="{num(BALL, 2)}"'
    return f'<circle {at} fill="url(#{grad}f)"/><circle {at} fill="url(#{grad})" opacity=".5"/>'


def gradient(name, color, haze=0.0):
    stops = [(0, mix(color, "#ffffff", 0.62)), (.45, color), (1, mix(color, "#000000", 0.38))]
    return (f'<radialGradient id="{name}" cx=".34" cy=".3" r=".8">'
            + "".join(f'<stop offset="{num(o, 2)}" stop-color="{mix(c, HAZE, haze)}"/>' for o, c in stops)
            + "</radialGradient>")


def page(title, desc, ground, shadow, width, body, text):
    """A picture: the moving part `body` at the left, whose curves have the given width, with a shadow of the
    half width `shadow` at the height `ground` below it, and the text at the right."""
    font = "Inter,system-ui,-apple-system,'Segoe UI',Helvetica,Arial,sans-serif"
    parts = [
        f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {W} {HEIGHT}" width="{W}" height="{HEIGHT}" '
        f'font-family="{font}" role="img" aria-labelledby="t d">',
        f'<title id="t">{title}</title>',
        f'<desc id="d">{desc}</desc>',
        "<defs>",
        gradient("b", BLUE), gradient("g", GREEN), gradient("bf", BLUE, 0.5), gradient("gf", GREEN, 0.5),
        '<radialGradient id="shadow"><stop offset="0" stop-color="#141a2a" stop-opacity=".17"/>'
        '<stop offset=".6" stop-color="#141a2a" stop-opacity=".05"/>'
        '<stop offset="1" stop-color="#141a2a" stop-opacity="0"/></radialGradient>',
        "</defs>",
        f'<rect x=".5" y=".5" width="{W - 1}" height="{HEIGHT - 1}" rx="14" fill="{PAGE}" stroke="{INK}" '
        'stroke-opacity=".1"/>',
        f'<ellipse cx="{CX}" cy="{num(ground)}" rx="{shadow}" ry="11" fill="url(#shadow)"/>',
        f'<g fill="none" stroke-width="{width}" stroke-linecap="round">',
        *body, "</g>",
        # the text, in the manner of the page lukasliehr.github.io/energy-minimization
        f'<text x="{TX}" y="62" font-size="13" fill="{MUTED}">Harmonic energy of {N} points on S³</text>',
        *text,
        f'<line x1="{TX}" y1="346" x2="{W - 44}" y2="346" stroke="{INK}" stroke-opacity=".1"/>',
        f'<text x="{TX}" y="371" font-size="12" fill="{MUTED}">Minimal harmonic energy</text>',
        f'<text x="{TX}" y="404" font-size="27" font-weight="600" fill="{INK}" letter-spacing="-.5">{ENERGY}</text>',
        "</svg>",
    ]
    return "\n".join(parts) + "\n"


def lines(y, rows):
    """Lines of small text below each other."""
    return (f'<text font-size="12.5" fill="{MUTED}">'
            + "".join(f'<tspan x="{TX}" y="{y + 18 * k}">{row}</tspan>' for k, row in enumerate(rows)) + "</text>")


# ---- the two pentagons: the stereographic projection ----------------------------------------------
ALPHA, BETA = math.pi / 5, 0.0
R2 = math.sqrt(0.5)
POLE = (R2 * math.cos(ALPHA), R2 * math.sin(ALPHA), R2 * math.cos(BETA), R2 * math.sin(BETA))
# an orthonormal basis of the hyperplane orthogonal to the centre of the projection
UP = (R2 * math.cos(ALPHA), R2 * math.sin(ALPHA), -R2 * math.cos(BETA), -R2 * math.sin(BETA))
W1 = (-math.sin(ALPHA), math.cos(ALPHA), 0.0, 0.0)
W2 = (0.0, 0.0, -math.sin(BETA), math.cos(BETA))

IMAGE = [stereo(p, POLE, (W1, W2, UP)) for p in Q]
RING = math.sqrt(2)                      # the radius of the two circles
CENTRE = (1.0, -1.0)                     # the heights of their centres
# the circle 0, of the first pentagon, lies in the plane of W1 and UP; the circle 1, of the second, in that of
# W2 and UP
CIRCLE = [0] * 5 + [1] * 5
for i, q in enumerate(IMAGE):
    c = CIRCLE[i]
    assert abs(q[1 - c]) < 1e-12 and abs(math.dist(q, (0, 0, CENTRE[c])) - RING) < 1e-12
AXIS_POINT = [i for i in range(N) if abs(IMAGE[i][0]) < 1e-9 and abs(IMAGE[i][1]) < 1e-9]
# a vertex of each pentagon lies on the axis: the near end of the circle 0 and the far end of the circle 1
assert AXIS_POINT == [3, 5] and IMAGE[3][2] > -1 and IMAGE[5][2] < -1

# the rotation of 180 degrees about the axis maps the picture to itself
PARTNER = [min(range(N), key=lambda j: math.dist((-IMAGE[i][0], -IMAGE[i][1], IMAGE[i][2]), IMAGE[j]))
           for i in range(N)]
assert all(math.dist((-IMAGE[i][0], -IMAGE[i][1], IMAGE[i][2]), IMAGE[PARTNER[i]]) < 1e-9 for i in range(N))
assert all(CIRCLE[i] == CIRCLE[PARTNER[i]] for i in range(N))

# A half of a circle is a pair (circle, side): the points of the circle whose coordinate along the horizontal
# direction of its plane has the sign `side`.
HALVES = [(0, 1), (0, -1), (1, 1), (1, -1)]


def half_of(i):
    return CIRCLE[i], (1 if IMAGE[i][CIRCLE[i]] > 0 else -1)


def angle_of(i):
    """The point `i` has the horizontal coordinate `RING sin t` and the height `CENTRE + RING cos t`."""
    c = CIRCLE[i]
    return math.atan2(IMAGE[i][c], IMAGE[i][2] - CENTRE[c])


# ---- the two pentagons: the picture ---------------------------------------------------------------
VIEW = (66.0, math.radians(13))          # the length of a unit in the picture, the elevation of the camera


def horizontal(c, theta):
    """The horizontal unit vector of the plane of the circle `c` after a rotation by `theta`, as the pair
    (to the right, towards the camera)."""
    a = theta + c * math.pi / 2
    return math.cos(a), math.sin(a)


def place(c, t, theta):
    """The place of the point of the circle `c` with the angle `t`, and its depth in units of the radius."""
    hx, hd = horizontal(c, theta)
    s = RING * math.sin(t)
    return (*screen(VIEW, s * hx, s * hd, CENTRE[c] + RING * math.cos(t)), math.sin(t) * hd)


def depth_of(h, theta):
    """The depth of the middle of a half, in units of the radius: positive on the side of the camera."""
    c, side = HALVES[h]
    return side * horizontal(c, theta)[1]


def slot_of(h, theta):
    """The layer of a half. The circle that is seen more from the side is the outer one: its far half is drawn
    first (0) and its near half last (2). The two halves of the other circle are drawn in between (1). At a
    crossing of the two circles the order is then the order of the depths."""
    d = depth_of(h, theta)
    return 1 if abs(d) < R2 else (0 if d < 0 else 2)


# the layers change at the rotations 45, 135, ... degrees, in the middle between two stored positions, as the
# function `switched` assumes; at these rotations the two halves that change their order do not meet in the
# picture
EVENTS = [k for k in range(1, 2 * STEPS) if abs(math.cos(2 * (START + k * math.pi / (2 * STEPS)))) < 1e-9]
assert EVENTS and all(k % 2 == 1 for k in EVENTS)


def half_path(h):
    """A half of a circle as two cubic curves, from its top to its bottom. The picture of a circle under a
    projection without perspective is an affine image, and so are the control points of the curves. The colour
    fades with the depth of the half."""
    c, side = HALVES[h]
    ctrl = [(0, 1), (KAPPA, 1), (1, KAPPA), (1, 0), (1, -KAPPA), (KAPPA, -1), (0, -1)]
    ds, colors = [], []
    for th in THETAS:
        hx, hd = horizontal(c, th)
        p = [screen(VIEW, side * RING * u * hx, side * RING * u * hd, CENTRE[c] + RING * v) for u, v in ctrl]
        f = [f"{num(x)} {num(y)}" for x, y in p]
        ds.append(f"M{f[0]}C{f[1]} {f[2]} {f[3]}C{f[4]} {f[5]} {f[6]}")
        colors.append(mix(COLOR[c], HAZE, 0.62 * (1 - depth_of(h, th)) / 2))
    return (f'<path d="{ds[0]}" stroke="{colors[0]}">' + animation("animate", "d", ds)
            + animation("animate", "stroke", colors) + "</path>")


def vertex(i):
    """A vertex of a pentagon; the vertex on the axis of its circle does not move."""
    c = CIRCLE[i]
    if i in AXIS_POINT:
        return fixed_point(*screen(VIEW, 0.0, 0.0, IMAGE[i][2]), GRAD[c])
    return moving_point([place(c, angle_of(i), th) for th in THETAS], GRAD[c])


def pentagons():
    """The moving part of the picture, from the farthest layer to the nearest. In a layer, a half of a circle
    is followed by its vertices. The vertex on the axis of a circle is the place where its two halves end. It
    follows the half that is drawn later and precedes the other vertices of this half: while the circle is the
    outer one, these lie in front of it and cover a part of it at some rotations."""
    paths = [half_path(h) for h in range(4)]
    parts = []
    for slot in range(3):
        for h, (c, side) in enumerate(HALVES):
            later = slot == 2 or (slot == 1 and side == -1)
            group = paths[h] + "".join(vertex(i) for i in AXIS_POINT if later and CIRCLE[i] == c)
            group += "".join(vertex(i) for i in range(N) if i not in AXIS_POINT and half_of(i) == HALVES[h])
            parts.append(switched(group, lambda th, h=h, slot=slot: slot_of(h, th) == slot))
    return [p for p in parts if p]


def shape(y, c, corners, turn, first, second):
    """A row of the legend: the points of one circle as they lie in the plane of that circle, where they
    form a regular polygon, and two lines of text. The stereographic projection does not show this."""
    cx, r = TX + 28, 25
    at = [(cx + r * math.sin(turn + 2 * math.pi * k / corners), y - r * math.cos(turn + 2 * math.pi * k / corners))
          for k in range(corners)]
    polygon = " ".join(f"{num(px)},{num(py)}" for px, py in at)
    return (f'<circle cx="{cx}" cy="{y}" r="{r}" fill="none" stroke="{COLOR[c]}" stroke-width="1.6" stroke-opacity=".45"/>'
            f'<polygon points="{polygon}" fill="{COLOR[c]}" fill-opacity=".07" stroke="{COLOR[c]}" stroke-width="1.2" '
            'stroke-opacity=".7" stroke-linejoin="round"/>'
            + "".join(f'<circle cx="{num(px)}" cy="{num(py)}" r="4.6" fill="url(#{GRAD[c]})"/>' for px, py in at)
            + f'<text x="{TX + 70}" y="{y - 3}" font-size="14" fill="{INK2}">{first}</text>'
            f'<text x="{TX + 70}" y="{y + 15}" font-size="12.5" fill="{MUTED}">{second}</text>')


def check_pentagons():
    """After 180 degrees the picture is the first picture: every half and every point stands where its
    partner stood."""
    first, last = THETAS[0], THETAS[-1]
    for h, (c, side) in enumerate(HALVES):
        g = HALVES.index((c, -side))
        assert abs(depth_of(h, last) - depth_of(g, first)) < 1e-9 and slot_of(h, last) == slot_of(g, first)
        assert all(abs(u - v) < 1e-9 for t in (0.3, 1.2, 2.5)
                   for u, v in zip(place(c, side * t, last), place(c, -side * t, first)))
    for i in range(N):
        if i not in AXIS_POINT:
            j = PARTNER[i]
            assert half_of(j) == (CIRCLE[i], -half_of(i)[1])
            assert all(abs(u - v) < 1e-9 for u, v in zip(place(CIRCLE[i], angle_of(i), last),
                                                         place(CIRCLE[j], angle_of(j), first)))


def svg_pentagons():
    return page(
        "A minimizer for 10 points on the three-sphere: two regular pentagons on orthogonal great circles",
        "Ten points on the unit sphere of four-dimensional space, in a stereographic projection: a regular pentagon "
        "on a great circle and a regular pentagon on the orthogonal great circle. The two great circles appear as "
        "two linked circles, which rotate about their common axis. The projection changes the spacing of the points, "
        "so the two pentagons are also drawn flat, each in the plane of its circle, where the points are evenly "
        f"spaced. The harmonic energy {ENERGY} of this configuration is the minimum for 10 points.",
        screen(VIEW, 0.0, 0.0, -1 - RING)[1] + 22, round(VIEW[0] * 1.2), "3.2", pentagons(), [
            f'<text font-size="23" font-weight="600" fill="{INK}" letter-spacing="-.35">'
            f'<tspan x="{TX}" y="93">Two regular pentagons on</tspan>'
            f'<tspan x="{TX}" y="121">orthogonal great circles</tspan></text>',
            # the two circles as they are: each one flat, in its own plane
            shape(172, 0, 5, math.pi / 5, "Five points: a regular pentagon", "on a great circle"),
            shape(238, 1, 5, math.pi, "Five points: a regular pentagon", "on the orthogonal great circle"),
            lines(290, ["Left: both circles in a stereographic projection of S³.",
                        "It shows that they are linked, but it changes the spacing",
                        "of the points, which is even on each circle."]),
        ])


# ---- the Petersen configuration: the stereographic projection -------------------------------------
# the centre of the projection is the point opposite to the vertex 4 of the simplex
OPPOSITE = tuple(-x / math.sqrt(dot(SIMPLEX[4], SIMPLEX[4])) for x in SIMPLEX[4])
# an orthonormal basis of the hyperplane orthogonal to it; the last vector points from the midpoint of the
# edge 12 of the simplex to the midpoint of the edge 03
BASIS = ((1.0, 0.0, 0.0, 0.0), (0.0, 1.0, 0.0, 0.0), (0.0, 0.0, 1.0, 0.0))
assert all(abs(dot(OPPOSITE, w)) < 1e-12 for w in BASIS)

IMAGE_P = [stereo(p, OPPOSITE, BASIS) for p in P]
INSIDE = [4 in e for e in EDGES]         # the points of the four edges at the vertex 4
R_OUT, R_IN = (1 + math.sqrt(6)) / S5, (2 * math.sqrt(2) - math.sqrt(3)) / S5
for i, q in enumerate(IMAGE_P):
    # a regular tetrahedron inside a regular octahedron, whose vertices lie on the three axes of the coordinates
    want = [R_IN / math.sqrt(3)] * 3 if INSIDE[i] else [0.0, 0.0, R_OUT]
    assert all(abs(x - y) < 1e-12 for x, y in zip(sorted(abs(x) for x in q), want))
AXIS_P = [i for i in range(N) if abs(IMAGE_P[i][0]) < 1e-9 and abs(IMAGE_P[i][1]) < 1e-9]
assert [EDGES[i] for i in AXIS_P] == [(0, 3), (1, 2)]   # the upper and the lower vertex of the octahedron

# the rotation of 180 degrees about the axis maps the picture to itself: it belongs to the symmetry of the
# simplex that exchanges the vertices 0 and 3 and the vertices 1 and 2
TWIN = [EDGES.index(tuple(sorted((3, 2, 1, 0, 4)[v] for v in e))) for e in EDGES]
assert all(math.dist((-IMAGE_P[i][0], -IMAGE_P[i][1], IMAGE_P[i][2]), IMAGE_P[TWIN[i]]) < 1e-9 for i in range(N))

VIEW_P = (86.0, math.radians(25))        # the length of a unit in the picture, the elevation of the camera
WIDTH_P = 2.2                            # the width of an arc in the picture


def along(ctrl, t):
    """The point with the parameter `t` of the cubic curve with the control points `ctrl`."""
    w = ((1 - t) ** 3, 3 * (1 - t) ** 2 * t, 3 * (1 - t) * t ** 2, t ** 3)
    return tuple(sum(wk * p[k] for wk, p in zip(w, ctrl)) for k in range(3))


def circle_arc(a, b):
    """The control points of a cubic curve along the image of the arc of the great circle between the points
    `a` and `b` of P. The image is an arc of a circle: if `m` is the point of the plane of the great circle that
    is nearest to the centre of the projection, and `q = 1 - |m|²`, then the circle has the centre `m / q`, in
    the coordinates of the picture, and the radius `1 / √q`."""
    g, u, v = dot(P[a], P[b]), dot(OPPOSITE, P[a]), dot(OPPOSITE, P[b])
    s, t = (u - g * v) / (1 - g * g), (v - g * u) / (1 - g * g)
    m = [s * x + t * y for x, y in zip(P[a], P[b])]
    q = 1 - dot(m, m)
    centre, radius = [dot(m, w) / q for w in BASIS], 1 / math.sqrt(q)
    # the radius is √(7/5) between two vertices of the octahedron and √(14/5) for the other arcs
    assert abs(q - (5 / 14 if INSIDE[a] or INSIDE[b] else 5 / 7)) < 1e-12
    e, f = ([x - c for x, c in zip(IMAGE_P[i], centre)] for i in (a, b))
    cos = dot(e, f) / radius ** 2
    for k in range(1, 8):
        # the arc of the great circle lies on this circle, between the two ends
        p = [(8 - k) * x + k * y for x, y in zip(P[a], P[b])]
        r = [x - c for x, c in zip(stereo([x / math.sqrt(dot(p, p)) for x in p], OPPOSITE, BASIS), centre)]
        x, y = (dot(r, e) - cos * dot(r, f)) / (1 - cos * cos), (dot(r, f) - cos * dot(r, e)) / (1 - cos * cos)
        assert abs(dot(r, r) - radius ** 2) < 1e-9 and x > 0 and y > 0
        assert all(abs(z - (x * ze + y * zf) / radius ** 2) < 1e-9 for z, ze, zf in zip(r, e, f))
    h = 4 / 3 * math.tan(math.acos(cos) / 4) / math.sqrt(1 - cos * cos)
    ctrl = [IMAGE_P[a], tuple(z + h * (zf - cos * ze) for z, ze, zf in zip(IMAGE_P[a], e, f)),
            tuple(z + h * (ze - cos * zf) for z, ze, zf in zip(IMAGE_P[b], e, f)), IMAGE_P[b]]
    # the cubic curve leaves the circle by less than a third of a unit of the picture
    assert all(abs(math.dist(along(ctrl, k / 16), centre) - radius) * VIEW_P[0] < 1 / 3 for k in range(17))
    return ctrl


CONTROL = [circle_arc(a, b) for a, b in ARCS]
PIECES = 16                              # an arc as a chain of straight pieces, for the order of drawing
CHAIN = [[along(ctrl, j / PIECES) for j in range(PIECES + 1)] for ctrl in CONTROL]
# the radius of the picture: the distance of the middle of an arc of the octahedron from the origin
REACH = max(math.hypot(q[0], q[1]) for chain in CHAIN for q in chain)
assert abs(REACH - math.sqrt(2 / 5) - math.sqrt(7 / 5)) < 1e-9


def turned(q, theta):
    """A point of space after a rotation by `theta` about the vertical axis, as the triple
    (to the right, towards the camera, height)."""
    return (q[0] * math.cos(theta) - q[1] * math.sin(theta), q[0] * math.sin(theta) + q[1] * math.cos(theta), q[2])


def spot(q, theta):
    """The place in the picture of a point of space, and its depth."""
    right, depth, height = turned(q, theta)
    return (*screen(VIEW_P, right, depth, height), depth)


def discs(theta):
    """The ten points in the picture: the place, the depth and the radius of each."""
    return [(x, y, depth, BALL * (1 + 0.09 * depth / REACH)) for x, y, depth in (spot(q, theta) for q in IMAGE_P)]


# ---- the Petersen configuration: the order of drawing ---------------------------------------------
ARC, POINT = 0, 1


def meetings(theta):
    """The pairs (lower, upper) of an arc and a point, or of two arcs, that meet in the picture at the rotation
    `theta`; `lower` is the one behind the other at the place where they meet. An arc meets a point if it passes
    it and the point is not one of its ends. Two arcs meet where they cross, and where they leave a common end
    side by side. What happens below an end of an arc does not count: every arc is drawn below its two ends."""
    points = discs(theta)
    chains = [[spot(q, theta) for q in chain] for chain in CHAIN]
    boxes = [(min(p[0] for p in ch), max(p[0] for p in ch), min(p[1] for p in ch), max(p[1] for p in ch))
             for ch in chains]
    found = set()
    for x, chain in enumerate(chains):
        x0, x1, y0, y1 = boxes[x]
        for i, (px, py, pz, pr) in enumerate(points):
            # the arc meets the point if it comes nearer than `reach` to its centre
            reach = pr + WIDTH_P / 2 + 1
            if i in ARCS[x] or px < x0 - reach or px > x1 + reach or py < y0 - reach or py > y1 + reach:
                continue
            best = (reach ** 2, 0.0)
            for (ax, ay, az), (bx, by, bz) in zip(chain, chain[1:]):
                ux, uy = bx - ax, by - ay
                t = min(1.0, max(0.0, ((px - ax) * ux + (py - ay) * uy) / (ux * ux + uy * uy)))
                best = min(best, ((ax + t * ux - px) ** 2 + (ay + t * uy - py) ** 2, az + t * (bz - az)))
            if best[0] < reach ** 2:
                found.add(((ARC, x), (POINT, i)) if best[1] < pz else ((POINT, i), (ARC, x)))
    for x in range(len(chains)):
        for y in range(x + 1, len(chains)):
            x0, x1, y0, y1 = boxes[y]
            if boxes[x][0] > x1 or boxes[x][1] < x0 or boxes[x][2] > y1 or boxes[x][3] < y0:
                continue
            ends = [points[i] for i in set(ARCS[x] + ARCS[y])]
            for (ax, ay, az), (bx, by, bz) in zip(chains[x], chains[x][1:]):
                if min(ax, bx) > x1 or max(ax, bx) < x0 or min(ay, by) > y1 or max(ay, by) < y0:
                    continue
                for (cx, cy, cz), (dx, dy, dz) in zip(chains[y], chains[y][1:]):
                    # the piece from a to b of the arc x crosses the piece from c to d of the arc y
                    s1 = (bx - ax) * (cy - ay) - (by - ay) * (cx - ax)
                    s2 = (bx - ax) * (dy - ay) - (by - ay) * (dx - ax)
                    if s1 * s2 >= 0:
                        continue
                    s3 = (dx - cx) * (ay - cy) - (dy - cy) * (ax - cx)
                    s4 = (dx - cx) * (by - cy) - (dy - cy) * (bx - cx)
                    if s3 * s4 >= 0:
                        continue
                    t, s = s3 / (s3 - s4), s1 / (s1 - s2)
                    px, py = ax + t * (bx - ax), ay + t * (by - ay)
                    if all(math.hypot(px - ex, py - ey) > er - 1 for ex, ey, _, er in ends):
                        zx, zy = az + t * (bz - az), cz + s * (dz - cz)
                        found.add(((ARC, y), (ARC, x)) if zy < zx else ((ARC, x), (ARC, y)))
    for i, (px, py, pz, pr) in enumerate(points):
        # the places where the arcs with the end i leave the disc of this point
        leave = []
        for x, chain in enumerate(chains):
            if i in ARCS[x]:
                chain = chain if i == ARCS[x][0] else chain[::-1]
                (ax, ay, az), (bx, by, bz) = next(piece for piece in zip(chain, chain[1:])
                                                  if math.hypot(piece[1][0] - px, piece[1][1] - py) > pr)
                ux, uy, vx, vy = ax - px, ay - py, bx - ax, by - ay
                dot_uv, v2 = ux * vx + uy * vy, vx * vx + vy * vy
                t = (math.sqrt(dot_uv ** 2 - v2 * (ux * ux + uy * uy - pr * pr)) - dot_uv) / v2
                leave.append((ax + t * vx, ay + t * vy, az + t * (bz - az), x))
        # two of them lie side by side if these places are at most the width of an arc apart, or a little more
        found.update(((ARC, x), (ARC, y)) for ax, ay, az, x in leave for bx, by, bz, y in leave
                     if az < bz and math.hypot(ax - bx, ay - by) < WIDTH_P + 1)
    return found


# The two arcs from the point 03 to the points 02 and 23 cross each other twice during the stored turn, and
# each of them is in front at one of the two crossings. The same holds for the two arcs from the point 12 to
# the points 01 and 13. The two arcs from the point 24 to the points 04 and 34 leave it side by side twice, and
# each of them is in front once. So one arc of each pair is drawn twice, and each copy is visible for a part of
# the turn. The change is at the half step CHANGE, the rotation of 135 degrees, between the two meetings.
TWICE = [ARCS.index(tuple(EDGES.index(e) for e in pair))
         for pair in (((0, 2), (0, 3)), ((0, 1), (1, 2)), ((0, 4), (2, 4)))]
CHANGE = 45
assert CHANGE % 2 == 1                   # in the middle between two stored positions
# a part of the picture is a triple (ARC or POINT, number, copy)
PARTS = ([(ARC, x, copy) for x in range(len(ARCS)) for copy in range(2 if x in TWICE else 1)]
         + [(POINT, i, 0) for i in range(N)])


def half_step(k):
    """The rotation at the half step `k`: at a stored position if `k` is even, else in the middle between two."""
    return START + k * math.pi / (2 * STEPS)


def visible(part, k):
    """Whether a part is visible at the half step `k`."""
    kind, i, copy = part
    return not (kind == ARC and i in TWICE) or (k >= CHANGE if copy else k <= CHANGE)


def drawing_order():
    """The order in which the parts of the picture are drawn. It does not change during the turn, and it is
    right at every stored position and in the middle between two stored positions: where two parts meet in the
    picture, the one behind the other is drawn first, and every arc is drawn before its two ends."""
    behind = {(part, (POINT, i, 0)) for part in PARTS if part[0] == ARC for i in ARCS[part[1]]}
    for k in range(2 * STEPS + 1):
        for pair in meetings(half_step(k)):
            lower, upper = ([part for part in PARTS if part[:2] == half and visible(part, k)] for half in pair)
            behind.update((lo, up) for lo in lower for up in upper)
    order = []
    while len(order) < len(PARTS):
        free = [p for p in PARTS if p not in order and all(up != p or lo in order for lo, up in behind)]
        assert free, "there is no fixed order of drawing"
        order.append(free[0])
    return order


# ---- the Petersen configuration: the picture ------------------------------------------------------
def arc_path(x):
    """An arc as a cubic curve. The picture of the curve under a projection without perspective is an affine
    image, and so are its control points. The arc has the colour of its two ends, or the colour between blue
    and green if they differ, and the colour fades with the depth of the middle of the arc."""
    a, b = ARCS[x]
    color = mix(BLUE, GREEN, (INSIDE[a] + INSIDE[b]) / 2)
    middle = along(CONTROL[x], 0.5)
    ds, colors = [], []
    for th in THETAS:
        f = [f"{num(px)} {num(py)}" for px, py, _ in (spot(q, th) for q in CONTROL[x])]
        ds.append(f"M{f[0]}C{f[1]} {f[2]} {f[3]}")
        colors.append(mix(color, HAZE, 0.62 * (1 - turned(middle, th)[1] / REACH) / 2))
    return (f'<path d="{ds[0]}" stroke="{colors[0]}">' + animation("animate", "d", ds)
            + animation("animate", "stroke", colors) + "</path>")


def petersen(order):
    """The moving part of the picture: the arcs and the points in the order of drawing."""
    parts = []
    for part in order:
        kind, i, _ = part
        if kind == ARC and i in TWICE:
            parts.append(switched(arc_path(i), lambda th, part=part: visible(part, round((th - START) * 2 * STEPS / math.pi))))
        elif kind == ARC:
            parts.append(arc_path(i))
        elif i in AXIS_P:
            parts.append(fixed_point(*spot(IMAGE_P[i], 0.0)[:2], GRAD[INSIDE[i]]))
        else:
            parts.append(moving_point([(x, y, d / REACH) for x, y, d in (spot(IMAGE_P[i], th) for th in THETAS)],
                                      GRAD[INSIDE[i]]))
    return parts


def petersen_graph(cx, cy):
    """The legend: the Petersen graph on the ten points. The point of the edge `i j` of the simplex has the label
    `ij`, and a line joins two points if their edges have no common vertex."""
    outer, inner = ["12", "34", "01", "23", "04"], ["03", "02", "24", "14", "13"]
    number = {f"{i}{j}": n for n, (i, j) in enumerate(EDGES)}
    at = {number[label]: (cx + r * math.sin(2 * math.pi * k / 5), cy - r * math.cos(2 * math.pi * k / 5))
          for labels, r in ((outer, 54), (inner, 26)) for k, label in enumerate(labels)}
    # the drawing with a pentagon, a pentagram and five spokes is a drawing of this graph
    drawn = ([(outer[k], outer[(k + 1) % 5]) for k in range(5)] + [(outer[k], inner[k]) for k in range(5)]
             + [(inner[k], inner[(k + 2) % 5]) for k in range(5)])
    assert sorted(tuple(sorted((number[u], number[v]))) for u, v in drawn) == PETERSEN
    out = [f'<g stroke="{INK2}" stroke-width="1.2" stroke-opacity=".55">']
    out += [f'<line x1="{num(at[a][0])}" y1="{num(at[a][1])}" x2="{num(at[b][0])}" y2="{num(at[b][1])}"/>'
            for a, b in PETERSEN]
    out.append('</g><g font-size="9.5" font-weight="600" text-anchor="middle">')
    for label, i in number.items():
        x, y = at[i]
        color = COLOR[INSIDE[i]]
        out.append(f'<circle cx="{num(x)}" cy="{num(y)}" r="9.5" fill="{mix(color, PAGE, 0.82)}" stroke="{color}" '
                   f'stroke-width="1.2"/><text x="{num(x)}" y="{num(y + 3.4)}" fill="{INK}">{label}</text>')
    return "".join(out) + "</g>"


def check_petersen():
    """No two points touch in the picture, and after 180 degrees the picture is the first picture: every point
    and every arc stands where its partner stood."""
    for k in range(2 * STEPS + 1):
        points = discs(half_step(k))
        assert all(math.hypot(p[0] - q[0], p[1] - q[1]) > p[3] + q[3] for p in points for q in points if p is not q)
    first, last = THETAS[0], THETAS[-1]
    for i in range(N):
        assert all(abs(u - v) < 1e-9 for u, v in zip(spot(IMAGE_P[i], last), spot(IMAGE_P[TWIN[i]], first)))
    for x, (a, b) in enumerate(ARCS):
        # the partner of the arc; its control points in the order that belongs to the ends a and b
        ctrl = CONTROL[ARCS.index(tuple(sorted((TWIN[a], TWIN[b]))))][::1 if TWIN[a] < TWIN[b] else -1]
        assert all(abs(u - v) < 1e-9 for p, q in zip(CONTROL[x], ctrl) for u, v in zip(spot(p, last), spot(q, first)))


def svg_petersen():
    x = TX + 140
    return page(
        "A minimizer for 10 points on the three-sphere: the Petersen configuration",
        "Ten points on the unit sphere of four-dimensional space, in a stereographic projection: one point for each "
        "edge of a regular simplex with the vertices 0 to 4. Arcs of great circles join the 30 pairs of nearest "
        "neighbours, which are the pairs of edges with a common vertex; they appear as arcs of circles. The six points "
        "of the edges without the vertex 4 form an octahedron, and the four points of the edges at the vertex 4 form "
        "a tetrahedron inside it. The picture rotates about an axis through two opposite vertices of the octahedron. "
        "A second drawing shows the Petersen graph on the ten points, which joins the 15 pairs of edges without a "
        f"common vertex. The harmonic energy {ENERGY} of this configuration is the minimum for 10 points.",
        max(spot(q, th)[1] for chain in CHAIN for q in chain for th in THETAS) + 22, round(VIEW_P[0] * 1.45),
        num(WIDTH_P), petersen(drawing_order()), [
            f'<text x="{TX}" y="93" font-size="23" font-weight="600" fill="{INK}" letter-spacing="-.35">'
            'Petersen configuration</text>',
            petersen_graph(TX + 61, 196),
            f'<text x="{x}" y="151" font-size="14" fill="{INK2}">One point for each edge ij</text>',
            f'<text font-size="12.5" fill="{MUTED}"><tspan x="{x}" y="169">of a regular simplex with</tspan>'
            f'<tspan x="{x}" y="185">the vertices 0, 1, 2, 3, 4</tspan></text>',
            f'<text x="{x}" y="215" font-size="14" fill="{INK2}">Petersen graph: a line joins</text>',
            f'<text font-size="12.5" fill="{MUTED}"><tspan x="{x}" y="233">two edges without a common</tspan>'
            f'<tspan x="{x}" y="249">vertex, inner product −2/3</tspan></text>',
            lines(290, ["Left: a stereographic projection of S³. The arcs join the",
                        "30 other pairs, the nearest neighbours: two edges with a",
                        "common vertex, inner product 1/6. Green: the edges at 4."]),
        ])


# ---- the two files --------------------------------------------------------------------------------
def check_page(text):
    """The file is well-formed and has no script, and every stored position of every moving part lies inside
    the picture, at the left of the text. For a curve these are the positions of its control points, between
    which it lies."""
    xml.dom.minidom.parseString(text)
    assert "<script" not in text
    for values in re.findall(r'attributeName="(?:d|transform)"[^>]* values="([^"]*)"', text):
        numbers = [float(s) for s in re.findall(r"-?[0-9.]+", values)]
        assert 2 * BALL < min(numbers[0::2]) and max(numbers[0::2]) < TX - 4 * BALL
        assert 2 * BALL < min(numbers[1::2]) and max(numbers[1::2]) < HEIGHT - 4 * BALL


if __name__ == "__main__":
    folder = os.path.dirname(os.path.abspath(__file__))
    if len(sys.argv) == 4 and sys.argv[1] == "--at":
        # for a look at a later moment of the animations: python3 make_svg.py --at SECONDS FOLDER
        BEGIN, folder = f' begin="-{sys.argv[2]}s"', sys.argv[3]
    check_petersen()
    check_pentagons()
    for name, text in (("petersen-configuration.svg", svg_petersen()), ("two-orthogonal-pentagons.svg", svg_pentagons())):
        check_page(text)
        path = os.path.join(folder, name)
        with open(path, "w", encoding="utf-8") as f:
            f.write(text)
        print(path, len(text.encode()), "bytes")
