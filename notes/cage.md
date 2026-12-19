# Cages

Generators were mostly short Python programs plus a small C program, and aren't kept in the repository. Each certificate's `notes` has enough to rebuild its graph.

## Algebraic constructions

### Girth 5 and 6

- **Girth 5, amalgams:** points `(x,y)` with `x` in `0..k-3`, lines `[m,b]` with `m` in `0..k-3`, and `y, b` in `Z_q` for the smallest prime `q >= max(k-2, 5)`. Join `(x,y) ~ [m,b]` when `y = mx + b`, plus the inner cycles `(x,y) ~ (x,y±1)` and `[m,b] ~ [m,b±2]`. This gives a `k`-regular graph of girth 5 on `2(k-2)q` vertices, since a 4-cycle would need `±1 = ±2`. It matches n(5,5) = 30 and n(6,5) = 40, and is 5 to 50% above the records for k = 8..20. With Cayley inner graphs on an abelian group each block can only carry a cycle (degree 2). Two ways past that:
  - Inner graphs from the elliptic-semiplane papers (Funk; Abajo, Araujo-Pardo, Balbuena and others), which use field-based inner graphs.
  - The 2(q^2 - 1) graph below with non-Cayley inner graphs.
- **Brown's bounds:** Brown 1967 (CJM), (4.1), gives n(k,5) <= 2q(k-2) for a prime power q >= max(5, k-2), which is O'Keefe-Wong 1984's Theorem 1. Brown 1967 (J. London Math. Soc.), Theorem (5.3), gives f(k,6) <= 2qk for a prime power q >= k. The girth-5 values 84, 98, 128, 162, 220, 242, 312, 338, 448, 480, 512, 578 and 684 (k = 8..20) are this construction, so Exoo's 1998 values 84, 220 and 312 for k = 8, 12, 14 equal it.
- **(4,5): the Robertson graph**, from the 19-cycle with chords `i ~ i + c_i`. A chord list recalled from memory gave girth 4, so take the list from a certificate.
- **Girth 6, k-1 not a prime power:** the biaffine plane over GF(q) restricted to `k` slopes and `k` x-values, giving `2kq` vertices for the smallest prime power `q >= k`. This lands 2 to 18 above the literature. The `2(kq-2)`-type constructions and O'Keefe-Wong's 90 for k = 7 were not tried with this method.
- **Projective plane minus a flag, 2(q^2 - 1) vertices (k = 13, 19 at girth 6):** remove from the plane of order q a point, a line not through it, the points of that line and the lines through that point. In coordinates: points (x, y) other than (0, 0) and lines [a, b] other than [0, 0] over GF(q), joined when ax + by = 1. This is q-regular, two vertices fewer than Brown's 2q^2. Abreu, Funk, Labbate and Napolitano (2006) have formulas of these orders; that paper wasn't read.
- **Baer-subplane deletion (k = 15, 16 at girth 6):** PG(2,16) as the cyclic plane of a perfect difference set mod 273, found by a search over unions of orbits of the multiplier 2. Five of its elements are multiples of 13, so the residue classes mod 13 are 13 disjoint Baer subplanes. Deleting t of them leaves a (17 - t)-regular graph on 42(13 - t) vertices (built for t = 1 and 2).
- **(7,6) 90:** a bipartite graph with Z_15 acting on three orbits of points and three of lines, from a 3 x 3 table of subsets of Z_15 with sizes 1, 3, 3 in every row and column, found by backtracking in 3 s. The same search with one orbit, for Z_45 and for Z_3 x Z_15 (a relative difference set), found nothing. Baker 1978 gives the same order from an elliptic semiplane with 45 points and 45 lines, 7 on each, whose incidence graph is a (7,6)-graph; the two constructions weren't compared.
- **(9,5) 96 and (16,5) 336:** the 2(q^2 - 1) graph for q = 7 and 13, with a graph G added inside each class of points on a line through the origin and a graph H inside each class of parallel lines. Each class is a copy of Z_(q-1), by the powers of a primitive root. A 4-cycle through two points of a class and two lines of a class needs an edge of G and an edge of H with the same difference up to sign, so any G and H of girth at least 5 with disjoint sets of differences work, Cayley graphs or not. For q = 7: the hexagon 0-1-2-3-4-5 and the hexagon 0-2-4-1-5-3 (differences 1, and 2 and 3). For q = 13: two cubic graphs with differences in {1, 2, 3} and in {4, 5, 6}, from a backtracking search over the ways to split the six differences. These orders are Jørgensen's (2005); that paper wasn't read and the graphs weren't compared.
- **(8,5) 80:** points and lines are the elements of a group of order 40 with a normal subgroup N of order 5, joined when y = x d for d in a set D of six elements whose quotients d d'^-1 are all different and outside N, with a pentagon added in each coset of N (step 1 for points, step 2 for lines). That needs every element of D to act on N as 1 or -1. The groups Z_5 : Z_8 (any action, Z_40 included) and Z_5 : (Z_4 x Z_2) with the trivial action or an action of order 4 have no such D (exhaustive within this form). Z_5 : (Z_4 x Z_2) with Z_4 acting by inversion has one, and the search stopped there. The order equals Royle's 2001 graph; they weren't compared.

### Girth 7

- **(17,7) 8480:** the form of Abreu, Araujo-Pardo, Balbuena, Labbate and Salas's Construction 1: delete a vertex x of the incidence graph of W(3,16), its neighbours and the neighbours of all but two of them, and add perfect matchings among the neighbours of the deleted vertices. The matchings can't be chosen as freely as Lemma 6 of the paper reads. Its proof handles the sets X_ij and X_kj with the same j through a 1-factorization of K_q, and says that for different j the distances between the sets are at least 4. But two deleted points x_ij and x_kl on different lines through x aren't collinear, so they have q common neighbours besides x, and through each of these there is a line of X_ij meeting a line of X_kl. Built with the labels in increasing order and the 1-factorization {infinity, c}, a + b = 2c (mod 15), the graph had girth 6 (one attempt). What works: with x = (1,0,0,0) and the form x0 y1 - x1 y0 + x2 y3 - x3 y2, the lines on a deleted point (a, 0, 1, m) are paired by the involution v -> (v0 + m v1, v1, v2, v3). In suitable labels by GF(16), the correspondence between the lines on two deleted points is then a translation and the matching for m is x ~ x + m, so matchings with different m share no pair. This uses q even, as the paper's theorem does. Both versions of the paper (arXiv v1 and the journal's) were read.

### Girth 8

- **`k = q+1`, q a prime power:** the incidence graph of W(q). Its lines are the totally isotropic lines of PG(3,q) for `x0y1 - x1y0 + x2y3 - x3y2`.
- **`k = q`:** delete from W(q) the points collinear with a point P and the lines meeting a line L through P. This leaves a q-regular graph of girth 8 on `2q^3` vertices.
- **k = 15:** also remove a perfect matching. This verified, but was too slow to check at the time.
- **(16,8) 8032:** Bamberg, Bishnoi and Royle's Theorem 4.1 with a Baer subplane of the plane P^perp of W(3,16), built from the paper as read: 353 points and 353 lines are deleted.
- Gács-Héger 2008, Theorem 5.2, gives 2(k^3 - 2k) vertices for (k,8); the paper wasn't read, so those graphs for k = 7, 11, 13, 19 weren't built. The survey's n(7,8) <= 672 (Exoo's web page) is above Gács-Héger's 658.

### Girth 10 and 11: excision and splicing

- **(3,11) from the Tutte 12-cage:** delete an edge with the four other neighbours of its ends, and suppress the 8 vertices left with degree 2 (112 vertices). Deleting a subtree with t vertices leaves t + 2 vertices of degree 2, so t = 6 is the size that leaves 112. Of the four trees on 6 vertices with maximum degree 3, only this one works: no subtree that is a path, or a path of 5 vertices with one more leaf, keeps girth 11 (all 6-vertex subtrees were tried).
- **Exact-girth splicing for `g = 10` and `g = 11`** (`hashimoto-2026-cages`, `https://doi.org/10.5281/zenodo.24858352`, code and Lean 4 proofs at `https://github.com/ramuza0113-sketch/cage-problem-lean4`): explicit vertex-matching (`2d -> 2d - 1`, even `k`, `N - 1`), double-matching (`2d -> 2d - 1`, odd `k`, `N - 2`) and bipartite edge-bijection (`2d -> 2d - 2`, all `k >= 3`, `N - 2`) splices applied to `H(q)`, `H_1(q)` and the proved bipartite `(15, 12)`-subgraph of order `1958400` (`araujopardo-balbuena-heger-2010`, Theorem 4) improve all 13 bounds `(8..20, 10)` and 11 bounds `(7, 11)` and `(11..20, 11)`. Generators are in the repository for `(7, 11) <= 31456`, `(8, 10) <= 39214`, `(9, 10) <= 74896` and `(10, 10) <= 132858`. The same code, with GF(11) and GF(13) added to its field table and the base graphs and splices written as functions, builds the splices of `H(11)`, `H_1(11)`, `H(13)` and `H_1(13)` for `(11, 10..12)`, `(12, 10..11)`, `(13, 10..12)` and `(14, 10..11)`, in 33 s to 2 min each, printing 6 to 20 MB. With GF(16) = GF(2)[t]/(t^4 + t + 1) added, it builds those of `H(16)` and `H_1(16)` for `(16, 10..12)` and `(17, 10..11)`, in 334 to 397 s each, printing 61 to 73 MB; the cage checker then takes 8 to 14 hours on each of these 2.07 to 2.24 million vertex graphs on a laptop, well past the hour allowed. Rewritten that way, with q = 7 and 9 it gives the outputs of the generators for `(7, 12) <= 31458`, `(7, 11) <= 31456`, `(8, 10) <= 39214` and `(10, 10) <= 132858` byte for byte, a cheap check before changing q. Those generators have no vertex-matching splice; it takes a few lines after the double-matching one.
- **(7,10) 33614:** the Lazebnik-Ustimenko graph D(5,7), given as a generator (Lazebnik, Ustimenko and Woldar 1997, Theorem A with q = 7). D(5,q) for (8,10) 104976 and (9,10) 118098 are within reach of the faster checker.

### Girth 12

- **`k = q+1`:** the incidence graph of the split Cayley hexagon H(q). Points are on `X0X4 + X1X5 + X2X6 = X3^2`, and lines are the lines on it with `p12=p34, p54=p32, p20=p35, p65=p30, p01=p36, p46=p31`. The last equation is often misremembered as `p46=p03`, which gives the wrong number of lines. This gives 126, 728 and 2730 for q = 2, 3, 4 (k = 3, 4, 5), matching the Moore bound.
- **H(5), H(7), H(8), H(9)** (k = 6, 8, 9, 10) were built from the split octonions, and H(9) also has a generator from the quadric in PG(6,9). Each meets the Moore bound. The (10,12) generator, with GF(11) and GF(13) added to its field table and the long sparse6 header, gives (12,12) 354312 and (14,12) 804468, also at the Moore bound. The generators run in 35 s and 100 s.
- **(7,12) 31556:** the 7-regular induced subgraph of the H(7) incidence graph from the 1-good structure of Bamberg, Bishnoi and Royle. Their (11,12) 314116 hasn't been built.
- **Bilateral `(1, 0) + (0, 1)` excision in `H(q)`:** in any `r`-regular bipartite incidence system, the union of a point-closed `(s, 0)`-structure and a line-closed `(0, s)`-structure is unconditionally an `s`-good structure with exact line count `|L_1| + |L_2| - |L_1 cap L_2|`. Pair the conic-cone 4-space `S = {e = 0, f = a}` in `Q(6, q)` (`|L_1(S)| = q^4 + 3q^3 + q^2 + q + 1`) with the hyperbolic hyperplane `H_lambda : a + c + lambda f = 0` (`lambda = gamma(gamma - 1)` for `gamma` in `F_q \ {0, 1}` with `2*gamma != 1`, giving `Q^+(5, q)` of `q^3 + 2q^2 + 2q + 1` lines). Then `|L_1(S) cap L_{H_lambda}| = (q + 1)^2` and `n(q, 12) <= 2(q^5 - 3q^3 - q^2)` for every prime power `q >= 4`. A generator for `(7, 12) <= 31458` exists, and the formula improves `k in {7, 11, 13, 16, 19}`. In characteristic 3 (`q = 3^e`), applying the Plucker Tits polarity to `S' = {b = 0, d = a}` gives `|L_2(S')| = 3q^3 + 3q^2 + q + 1` and `|L_1(S) cap L_2(S')| = 3q^2 + 12q + 1`, proving `n(3^e, 12) <= 2(3^{5e} - 5 * 3^{3e} + 11 * 3^e)` (first strict improvement past `k = 20` is `n(27, 12) <= 28501578`). Over every lambda in GF(q) for q = 7, 11 and 13, the deletion leaves a q-regular graph, and its order is the formula's exactly when lambda = gamma(gamma - 1) as above (2 and 6 for q = 7; 1, 2, 6 and 9 for q = 11; 2, 4, 6, 7 and 12 for q = 13). lambda = -1/4, which is gamma = 1/2, gives 2q^2 more vertices: 31556, 314116 and 729404, Bamberg, Bishnoi and Royle's orders for (7,12), (11,12) and (13,12) (the graphs weren't compared). The other nonzero lambda give 4q^2 more, and lambda = 0, where every line of the hyperplane meets S, more still (32242, 316778 and 733798). For q = 16 the formula's order 2072064 comes from the seven lambda = gamma(gamma - 1) = gamma^2 + gamma, numbered 1 to 7 in the generator's GF(16), and there is no gamma = 1/2 in characteristic 2; the other nonzero lambda give 4q^2 more (2073088), and lambda = 0 gives 2080768. Pitfall: the `(7, 12)` generator uses lambda = 6 = -1, which is gamma(gamma - 1) only when gamma^2 - gamma + 1 has a root, as it does for q = 7 and 13 but not 11, where lambda = -1 gives 314358.

### Cayley graphs of PSL(2, p), girth 13 to 16

In every group with abelian derived subgroup (including `AGL(1, R)` and every metacyclic group), `[x, y]` and `[x^{-1}, y]` commute, forcing the universal length-7 collision `x y x^{-1} y^{-1} x^{-1} y x = x^{-1} y x y^{-1} x y x^{-1}` and capping girth at `<= 14` whenever two distinct non-involutive generator pairs are present. Switching to `PSL(2, p)` and bipartite coset generators in `PGL(2, p) \ PSL(2, p)` gives `(7, 10) <= 24360` (`p = 29`), `(5, 13) <= 285852` (`p = 83`), `(5, 14) <= 388944` (`p = 73`), `(4, 15) <= 51888` (`p = 47`) and `(4, 16) <= 103776` (`p = 47`), with generators in the repository for `(7, 10)`, `(4, 15)` and `(4, 16)`. Edge-addition on `B_2(0)` in `W(3, 8)` and `W(3, 16)` cannot reach girth 7, because generalized quadrangles have diameter 4.

Including involutions among the generators (all-involution or hybrid pair+involution sets) reaches smaller primes in the same groups: `(4, 16) <= 79464` from 4 involutions in `PGL(2, 43) \ PSL(2, 43)` (an exhaustive search over all 235,280 non-involution generator pairs in `PGL(2, 43) \ PSL(2, 43)` found no girth-16 graph), `(5, 13) <= 113460` from 2 inverse pairs and 1 involution in `PSL(2, 61)`, and `(5, 14) <= 300696` from 2 inverse pairs and 1 involution in `PGL(2, 67) \ PSL(2, 67)`.

The Lubotzky-Phillips-Sarnak graphs X^{p,q} are Cayley graphs in the same groups, on the p + 1 integer quaternions of norm p reduced mod q: PGL(2, q), bipartite, when p is a non-square mod q, and PSL(2, q) otherwise. For p = 5 (degree 6) the bipartite ones, built for every prime q < 200, have girth 6 for q = 7; 8 for 13, 17, 23; 10 for 37, 47; 12 for 43, 53, 67, 73, 83, 97, 103, 107, 113; and 14 for 127, 137, 157, 163, 167, 173, 193, 197. This is 2 * ceil(2 * log_5 q), the formula remembered from Biggs and Boshier 1990 (not read), except for q = 43 and 53, where it is 2 more. So `(6, 14) <= 2048256` (q = 127) is a graph from the 1988 literature, and searches over other generating sets of PGL(2, q) for (6, 14) only gain for q < 127. The same formula puts the first girth-16 graph of degree 6 at q = 283 (22664904 vertices, not built). Deleting a perfect matching from a bipartite graph lowers the degree by one and keeps the girth at least as large, but gives nothing near the degree-5 records.

## Cyclic voltage lifts

For girth 7, 9, 10, 11 and 13 to 16, graphs are lifts of a small base graph over `Z_m`:

- K_{k+1} for g <= 10;
- Petersen, Heawood or the incidence graph of PG(2,3) for larger g;
- the Robertson graph or the (5,5) amalgam for odd g >= 11.

The search is min-conflicts: fix the voltages on a spanning tree to 0, and for each other edge in random order count, for every voltage, the closed non-backtracking walks shorter than g through that edge that it would make zero. Pick a least-conflict voltage, with 5% random moves. A full sweep with no conflicts means girth >= g, and an exact lift BFS then confirms girth == g. Each m was given 30 to 200 s of CPU, stepping m down by about 7% until it failed.

An abelian lift has a zero-voltage closed walk of length `2(a+b+c)` for every theta subgraph with paths of lengths a, b, c. So lifts of K_{k+1} have girth at most 10, and a base with larger girth is needed for larger g.

What it reached (orders, with the literature value in brackets where one was compared):

| Girth | Base | Values |
| --- | --- | --- |
| 7 | K_{k+1} | (4,7) = 120 (67), (5,7) = 180 (152), (6,7) = 490 (294), (7,7) = 1096, (8,7) = 2142, (9,7) = 4030, (10,7) = 7051, (11,7) = 10704, (12,7) = 17173, (13,7) = 26040 |
| 9 | K_{k+1} | (3,9) = 60 (58), (4,9) = 325 (270), (5,9) = 1434 |
| 10 | K_{k+1} | (3,10) = 72 (70), (4,10) = 450 (320), (5,10) = 2484 (1296), (6,10) = 11200 |
| 11 | Petersen | (3,11) = 220 (112) |
| 11 | Robertson | (4,11) = 2793 |
| 13, 15 | Petersen | (3,13) = 490 (272), (3,15) = 920 (620) |
| 14, 16 | Heawood | (3,14) = 616 (384), (3,16) = 1540 (936) |

Failures:

- (4,13) on the Robertson graph, up to n = 12863.
- (4,14) on PG(2,3) and W(3), up to n = 9680.
- (5,11) on the (5,5) amalgam, up to n = 13530.

The m needed grows roughly like `W^0.64`, where W is the number of closed non-backtracking walks shorter than g per base vertex. For K_{k+1} and g = 7, W is about `k^5`. So lifts get far from the Moore bound as k grows: about 2.3x the Moore bound for (4,7) and 7.7x for (10,7). Cubic cases come out 1.03x to 2x the records.

Abelian lifts of small bases need well beyond the checkable size for g = 7 with k >= 14, g = 9 with k >= 8, g = 10 with k >= 7, g = 11 with k >= 5, and g = 13 to 16 with k >= 4 ((4,15) and (4,16) were not tried with lifts). Matching the literature in small cases ((4,7) = 67, (3,13) = 272, (3,14) = 384, (4,9) = 270, (4,10) = 320) needs the published constructions, mostly Exoo's voltage graphs over non-cyclic groups or tailored base graphs. Untried ideas:

- non-abelian voltage groups;
- lifts of a good (k,g-1) or (k,g-2) graph instead of K_{k+1};
- known algebraic families, such as excisions from generalized polygons for (k,10) and (k,11), or Lazebnik-Ustimenko-Woldar graphs for large even g.

## Cubic graphs from LCF notation

(3,10) 70 from the LCF notation `[-29, -19, -13, 13, 21, -27, 27, 33, -13, 13, 19, -21, -33, 29]^5`, usually given for the Harries graph. It was written from memory, so the name isn't checked, but the graph is. A second 70-entry LCF list, remembered as the Balaban 10-cage's, also gives a cubic graph of girth 10.

## Published graph collections

Sources of graphs that can be converted to witnesses (check regularity and girth, keep the vertex numbering, convert to sparse6):

- **Exoo's cage page** (https://isu.indstate.edu/ge/CAGES/): adjacency lists for (3,14), (3,16), (4,7), (4,9), (4,10), (5,10), (7,7), (7,8), (10,5), (12,5) and (13,5), each checked in under 10 s. It also has a 1998 note on girth 5 (84, 126, 160, 220, 240, 312 for k = 8, 10..14; (4,7) 72) and graphs for (4,9) 318 and (5,7) 198. Its 1999-2003 snapshots list some girth-5 values worse than that note; the O'Keefe-Wong 1984 values they would replace couldn't be read.
- **Exoo et al. 2026** (`exoo-et-al-2026`, arXiv:2511.07247; repository https://github.com/AGT-Kulak/smallRegGirthGraphs, commit 8031c913c757, GPL-3.0): graph6 files. Each girth-7 file holds many graphs (100 in the (14,7) file) and the first was taken. Converted and checked in at most 3 s. Version 3 improves (5,9) to 1056 (graph n1056_k5_g9.g6, same repository, commit of 2026-11-26), while the journal version gives 1116. No file for (4,9) 270 was found among the repository's cage and record graphs (its two zip archives of other graph classes weren't opened).
- **House of Graphs cages page:** rendered by JavaScript, but its text (record table, list of recent updates with dates, references) is in the script bundle `https://houseofgraphs.org/assets/index-*.js`, linked from the page's HTML, which can be downloaded and searched. The graphs are at `https://houseofgraphs.org/data/cages/k<k>_g<g>_n<n>.g6` or `.s6` (the larger ones sparse6; graph6 ones were converted to sparse6 with the same numbering), each checked in under a second. They include personal communications from Jooken, Canli, Poláček, Stubbe, Saint and Millions. Millions's deposit (doi:10.5281/zenodo.24695543) credits the girth-7 construction to A. Canli's repositories (github.com/arhancanli), which weren't read.
- **SuiteSparse Matrix Collection**, sequence AG-Monien/cage (45 cage graphs as Matrix Market, https://cise.ufl.edu/research/sparse/MM/AG-Monien/cage.tar.gz): `cage_3_9.1` (the first of its 18 graphs on 58 vertices), `cage_3_13` and `cage_3_15` are usable. Pitfall: `cage_9_6` and `cage_10_6` have girth 4, not 6, so they aren't what their names say. Its `cage_3_14` has 406 vertices, `cage_4_7` 76, `cage_8_5` 94 and `cage_9_5` 118, all worse than other known graphs.
- **Taghiyev's Zenodo deposits** (CC BY 4.0; doi:10.5281/zenodo.24060987, zenodo.24121626, zenodo.24114698), AI-assisted: sparse6 files for girths 7, 9, 10, 11, 13 and 14. Each was read by two decoders and checked for order, regularity and girth. Reading a graph and testing its girth (BFS from every vertex on bitsets) took at most 24 s for the small ones, the slowest being (4,14). The girth-9 deposit has two versions; Zenodo lists the same sizes and MD5 checksums for the k = 6 and 7 files in both. The girth-9 and girth-11 graphs for k = 16..20 are files of 58 to 189 MB with 2 to 4.7 million vertices, which weren't downloaded, as checking would take hours; most are described as built from H(q), so a generator for that construction could build them.
- Other graphs: Royle's "Cages of higher valency" page (archived 1999-2008; snapshots after 2008-09 weren't retrievable), Bannai-Ito 1973 (scanned copy couldn't be decoded).

## Checker cost and size limits

The checker's girth test originally ran a BFS from every vertex, to depth about g/2, on Python big integers, at a cost of roughly `n * (1 + k + ... + k(k-1)^(floor((g-2)/2)-1)) * n/64`. Measured CPU times with that version:

- W(13) minus a flag (13,8), n = 4394: 32 s.
- W(13) (14,8), n = 4760: 47 s.
- (13,7) lift, n = 26040: 59 s.
- (6,10) lift, n = 11200: 78 s.
- H(5) (6,12), n = 7812: 190 s.
- (15..20, 8) from W(16), W(17) and W(19), n = 8192 to 14480: well over 2 minutes; W(16), W(17), W(19) took 81 s, 125 s and 274 s for (17,8) 8738, (18,8) 10440, (20,8) 14480.

Girth 7 is cheap per vertex because the BFS depth is only 2. A lift of K_15 for (14,7) would need about 36000 vertices.

A numpy bit-parallel search over edge arrays brought the 12 to 172 s cases down to 0.1 to 2.1 s, and a 118,098-vertex D(5,9) checks in about 45 s at about 300 MB. Larger cases with that checker on a laptop: (9,9) 65536 in 10 s, (10,9) 104976 in 31 s, (11,9) 118098 in 42 s, (10,11) 132811 in 50 s, (12,9) 292820 in 5.5 min, (13,9) 322102 in 6 min, (14,9) 685464 in 28 min, (15,9) 742586 in 38 min, (12,12) 354312 in 5 min, (14,12) 804468 in 29 min, (17,12) 2236962, H(16), in 5.7 hours (20513 s), and (18,12) 3017196, H(17), in 11.5 hours (41293 s). The splices of H(11), H_1(11), H(13) and H_1(13), checked two or three at a time, took 8 to 10 min for 313872 to 354311 vertices and 48 to 66 min for 729064 to 804467; (14,11) 804467 alone took 28 min (1679 s). A C version of the same bit-parallel search (512 roots per pass), run alongside, took 44 to 62 s and 9 to 32 min for the two groups, so the gain from compiling fell from about tenfold to between 1.6 and 5 times as n grew. The time grows about as n^2 k: scaling H(16) that way predicted 11.0 hours for H(17), and scaling H(17) gives about 38 hours for H(19) (k = 20, 5.2 million vertices). The generator builds H(16) with GF(16) = GF(2)[t]/(t^4 + t + 1) added to its field table, in 6 minutes, and prints 73 MB; H(17), with GF(17) added, takes 8 minutes and prints 104 MB. H(19) can't be a generator witness in sparse6 however long a check may take: sparse6 spends 1 + 23 bits on each of its 52273200 edges, at 6 bits a byte, so in any vertex order it is at least 209092800 bytes, and the checker reads sparse6 all at once, up to 200000000 bytes. That limit doesn't apply to a witness with automorphisms, whose lines are read as a stream, so H(19) with the SL(3, 19) automorphisms above is possible (not tried). Witnesses over about 500 kB, even with xz -9e (for example (9,9) 65536 is 600 kB), need a generator or attestation by link with a SHA-256; (8,9) 38871, (8,11) 39177 and (9,11) 74368 fit as xz (268, 285 and 385 kB).

### Automorphisms

A witness can give automorphisms of its graph (see the Cages section of `certificates/README.md`), and the checker then searches only from one vertex per orbit. Up to a few hundred orbits cost about one pass of 512 roots, and a few thousand only a few passes. Groups used so far:

- **Cayley graphs joining x to x s:** left multiplication by group elements. For the PGL(2, 157) graph of (5,16) 3869736, `[[1, 1], [0, 1]]` and `[[0, 1], [1, 0]]` generate PSL(2, 157), with 2 orbits. The check took 20 s instead of 18.7 hours.
- **H(q) in the quadric coordinates of the generators,** with points `(a, v, w)`, `v = (b, c, d)` and `w = (e, f, g)`, and lines from Zorn's vector-matrix product: `(a, v, w) -> (a, A v, A^-T w)` for A in SL(3, q) is an automorphism of the split octonions, so a collineation. The cyclic permutation matrix and `I + E_12` generate SL(3, p) for prime p; for q = 16, `diag(t, 1/t, 1)` is added. This gives 6 orbits (4 of points, 2 of lines). H(16) and H(17) checked in 28 s and 39 s instead of 5.7 and 11.5 hours, and H(9) in 0.7 s instead of 65 s (62 orbits, with only the first two generators, which generate SL(3, 3)).
- **Other elements of G_2(q):** the derivations of Zorn's algebra, solved for over Q, form a 14-dimensional algebra. Its weight vectors for the torus `diag(t1, t2, t3)` on `v` (inverse on `w`) give 12 root elements X, with integer entries, and in all of them `X^2 / 2` is integral and `X^3 = 0`. So `x_r(s) = I + s X + s^2 X^2 / 2` is an automorphism over any field, characteristic 2 included. With weights `(3, 1, -4)` the positive roots are a = 1, b = 2, a + b = 3, 2a + b = 4, 3a + b = 5 and 3a + 2b = 7, and the root groups 3, 4, 5 and 7 (order q^4) fix every neighbour of the flag (point `g = 1`, line spanned by it and `b = 1`), as checked on H(8). To move them to another flag: search the products of the five negative root elements that move the point (q^5 of them, a few seconds with numpy for q = 16) for one taking the point there, then try the q elements of the remaining negative root group for the line, and conjugate.
- **Splices of H(16),** (17,10) and (17,11) 2236960: the splice removes a point and a line, and joins only their neighbours, so the conjugated q^4 group above keeps it. `x_r(1)` and `x_r(t)` for the four roots (8 matrices) give 4890 orbits, and each check takes about 95 s instead of 8 to 14 hours. With only `x_r(1)` the group is much smaller: on H(8), 4886 orbits rather than 258.
- **H_1(16),** (16,12) 2072064: the collineations that keep the cone S `{e = 0, f = a}` and the hyperplane `a + c + f = 0`. Testing the root elements and torus elements of the standard torus gives the torus element `(b, c, d) -> (b/t, c, t d)`, `(e, f, g) -> (t e, f, g/t)`, the root group of 3a + 2b, and in characteristic 2 one more involution, x_{-a}(1). These generate a group of order 480, or 1920 with the Frobenius map, which also keeps S and the hyperplane since they're defined over GF(2): 1156 orbits, checked in about 70 s. Over Q the stabilizer in the Lie algebra is 3-dimensional, but the third direction N has a non-integral `N^2 / 2`, so it gives no elements in characteristic 2.
- **Dead end, the splices of H_1(16),** (16,10) 2072062 and (16,11) 2072063: of those 1920 elements, 8 fix the splice's point (vertex 0) and only 4 also keep its pairing of neighbours, which follows vertex numbering. That leaves about 518000 orbits, roughly a quarter of the 8 to 14 hours. A splice at a flag of H_1(16) with a larger stabilizer might keep more symmetry, but that would be a different graph (not tried).

## Lower bounds from excess arguments

- Eroh-Schwenk 1999 exclude excess 2 at girth 5 for 5 <= k <= 11, so n(8,5) >= 68, n(10,5) >= 104 and n(11,5) >= 126.
- Kovács 1981 excludes k = l^2 + l + 3 as well as l^2 + l - 1, so it doesn't cover k = 9 or 15. A bound n(15,5) >= 230 attributed to it has no source; n(15,5) >= 228 (Brown 1967) stands. (9,5) >= 86 is Eroh-Schwenk's.
- Biggs-Ito 1980, Theorem A, excludes excess 3 when k >= 5, so the girth 10, 14 and 16 lower bounds are M + 4 for k >= 5 (M + 3 for k = 4). For k = 3, parity gives n(3,14) >= 258 and n(3,16) >= 514 from the same paper.
- Garbe 2015: no excess 2 at girth 9 for odd k, and at girth 13 for k = 5, 7, 15, 19, giving M + 4 with parity.
- Derivable but not stated in a source: n(11,6) >= 226 (Biggs-Ito 1980 with Adriaensen-Bamberg-Williford, arXiv:2611.17855, Cor. 2.9) and n(15,6) >= 426 (Bruck-Ryser with Biggs-Ito's k not 5, 7 mod 8 and parity).

## Pitfalls in the literature

- Araujo-Pardo-Balbuena-Héger 2010, Theorem 4, gives 1958400 for (15,12), not the survey's 1957376.
- Exoo 1996 (EJC 3, #R30) gives cubic graphs of girths 14, 15, 16 on 492, 1120 and 1400 vertices, which it calls smallest known, but Hoare's 406, S(31)'s 620 and Biggs's 990 were smaller.
- Royle's page dates several records earlier than the sources first used: (4,7) 76, 70, 67; (5,7) 272, 160, 152; (6,7) 504, 294; (7,7) 1332; (4,9) 504, 275; (8,5) 80 (Royle 2001); (12,5) 203; (4,10) 384. Its girth-5 entries before 2001 for k >= 8 are worse than Brown 1967.
- No graph was found for Exoo's 2012 value (5,10) 1296.

## Untried

- Faster compiled checking, or automorphisms in the witness, would make the remaining large generalized-polygon graphs certifiable.
- The 2(k^3 - 2k) construction of Gács-Héger, and Canli's repositories, haven't been read.
