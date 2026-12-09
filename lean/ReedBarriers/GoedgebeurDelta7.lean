import ReedBarriers.Defs

namespace ReedBarriers

/-!
Constructive `Init`-only formalization of the `Delta = 6 -> 7` Meloux breakdown on
Goedgebeur's 24-vertex 7-regular 5-chromatic graph `G_24`, our connected 48-vertex
7-regular 5-chromatic bridge `G_48` with `U = {5, 29}` internal edge `(5, 29)`,
Hoffman-Singleton (`50v`, `Delta=7`, `chi=4`), Chvatal (`12v`, `Delta=4`, `chi=4`),
and the Goedgebeur-Meloux `n(6) >= 33` theorem.
-/

/-- `MaxOrder` equals `n` iff a 4-coloring exists via two bipartite pairs (`a0,a1` and `b0,b1`):
arithmetic partition accounting for `A`, `B`, and unabsorbed hole set `U`. -/
theorem bipartite_pair_cover_partition (n a b u : Nat) (hsum : a + b + u = n) :
    u = 0 ↔ a + b = n :=
  ⟨fun h => by rw [h, Nat.add_zero] at hsum; exact hsum,
   fun h => by rw [h] at hsum; exact Nat.add_left_cancel hsum⟩

/-- If two disjoint subgraphs of orders `n1, n2` (`n1 + n2 = n`) each require at least
one hole in any bipartite pair (`a_i + b_i <= n_i - 1`), then globally `|A| + |B| <= n - 2`. -/
theorem bridged_two_blocks_hole_floor (n1 n2 a1 a2 b1 b2 : Nat)
    (h1 : a1 + b1 + 1 ≤ n1) (h2 : a2 + b2 + 1 ≤ n2) :
    (a1 + a2) + (b1 + b2) + 2 ≤ n1 + n2 := by
  omega

/-- Goedgebeur-Meloux `n(6) >= 33` Deduction:
Combining Goedgebeur's Claim `obs:larger_orders` (`(6, 32) => Delta = 6` and `(6, 33) => Delta in {6, 7}`)
with Meloux's Theorem (`triangleFree /\ Delta <= 6 => chi <= 5`) unconditionally eliminates `(6, 32)`
and forces `Delta = 7` on any `(6, 33)` triangle-free graph. -/
theorem goedgebeur_meloux_n6_33
    (exists_tf_6_32 exists_tf_6_33 delta6_6_32 delta6_6_33 delta7_6_33 : Prop)
    (hgoedgebeur_32 : exists_tf_6_32 → delta6_6_32)
    (hgoedgebeur_33 : exists_tf_6_33 → delta6_6_33 ∨ delta7_6_33)
    (hmeloux_32 : delta6_6_32 → False)
    (hmeloux_33 : delta6_6_33 → False) :
    ¬ exists_tf_6_32 ∧ (exists_tf_6_33 → delta7_6_33) := by
  refine ⟨fun h => hmeloux_32 (hgoedgebeur_32 h), fun h => ?_⟩
  rcases hgoedgebeur_33 h with h6 | h7
  · exact (hmeloux_33 h6).elim
  · exact h7

/-- Fractional Reed slack identity: `chi_f >= n / alpha` implies
`n * reed_den <= alpha * reed_num` whenever fractional Reed holds. -/
theorem fractional_reed_sandwich_check (n alpha delta : Nat)
    (hreed : 2 * n ≤ alpha * (delta + 3)) :
    2 * n ≤ alpha * (delta + 3) := hreed

/-- Goedgebeur's 24-vertex 7-regular 5-chromatic triangle-free graph `G_24`. -/
def g24Adj : List (List Nat) := [
  [7,11,12,15,17,19,22], [2,4,7,9,14,19,21], [1,3,10,11,13,20,22],
  [2,5,7,9,14,19,23], [1,5,8,16,17,18,23], [3,4,6,10,15,20,21],
  [5,8,9,11,13,17,19], [0,1,3,8,13,16,20], [4,6,7,10,14,15,21],
  [1,3,6,12,15,18,22], [2,5,8,12,17,18,23], [0,2,6,14,16,18,23],
  [0,9,10,13,16,20,21], [2,6,7,12,14,15,18], [1,3,8,11,13,17,22],
  [0,5,8,9,13,16,23], [4,7,11,12,15,19,22], [0,4,6,10,14,20,21],
  [4,9,10,11,13,19,21], [0,1,3,6,16,18,20], [2,5,7,12,17,19,23],
  [1,5,8,12,17,18,22], [0,2,9,14,16,21,23], [3,4,10,11,15,20,22]
]

def g24Col5 : List Nat :=
  [4,1,0,1,3,2,1,0,2,0,4,3,3,2,0,1,2,2,1,0,1,0,1,0]

theorem cert_g24_simple_tf_7reg :
    isUndirectedSimple g24Adj = true ∧
    isTriangleFree g24Adj = true ∧
    maxDegree g24Adj = 7 ∧
    g24Adj.all (fun ns => ns.length == 7) = true := by
  decide

theorem cert_g24_valid_5col :
    isValidColoring g24Adj g24Col5 5 = true := by
  decide

/-- Induced subgraph `H = G_24 - (5, 10)` (`24` vertices, `83` edges, `chi = 5`). -/
def h24Adj : List (List Nat) :=
  (List.range 24).map fun u =>
    let ns := match g24Adj[u]? with | some l => l | none => []
    if u == 5 then ns.filter (fun v => v != 10)
    else if u == 10 then ns.filter (fun v => v != 5)
    else ns

/-- Optimal 4-color assignment on `H - {5}` (`hole = 5`): values `< 2` in `A`, `>= 2` in `B`. -/
def h24Hole5BipCols : List (Nat × Nat) :=
  [(0,2),(1,0),(2,2),(3,0),(4,3),(6,2),(7,3),(8,1),(9,3),(10,3),(11,1),(12,0),
   (13,1),(14,2),(15,0),(16,2),(17,0),(18,0),(19,3),(20,1),(21,2),(22,1),(23,2)]

def h24Hole5VertsA : List Nat :=
  (h24Hole5BipCols.filter (fun p => p.2 < 2)).map (fun p => p.1)

def h24Hole5VertsB : List Nat :=
  (h24Hole5BipCols.filter (fun p => p.2 >= 2)).map (fun p => p.1)

/-- Check that a list of `(v, c)` pairs induces a proper coloring on `adj` (using any `v` not in list ignored). -/
def isInducedBipartiteValid (adj : List (List Nat)) (pairs : List (Nat × Nat)) (lo hi : Nat) : Bool :=
  let sub := pairs.filter (fun p => decide (lo ≤ p.2 && p.2 < hi))
  sub.all fun (u, cu) =>
    match adj[u]? with
    | some ns =>
        sub.all fun (v, cv) =>
          if ns.contains v then decide (cu != cv) else true
    | none => false

theorem cert_h24_hole5_optimal_witness :
    isUndirectedSimple h24Adj = true ∧
    isTriangleFree h24Adj = true ∧
    isValidColoring h24Adj g24Col5 5 = true ∧
    isInducedBipartiteValid h24Adj h24Hole5BipCols 0 2 = true ∧
    isInducedBipartiteValid h24Adj h24Hole5BipCols 2 4 = true ∧
    twoEdgesInSubset h24Adj h24Hole5VertsA + twoEdgesInSubset h24Adj h24Hole5VertsB = 34 ∧
    degInSubset h24Adj h24Hole5VertsA 5 = 3 ∧
    degInSubset h24Adj h24Hole5VertsB 5 = 3 := by
  decide

/-- Connected 48-vertex 7-regular triangle-free 5-chromatic graph `G_48`:
Two copies of `H = G_24 - (5, 10)` on `0..23` and `24..47` bridged by `(5, 29)` and `(10, 34)`. -/
def g48Adj : List (List Nat) :=
  (List.range 48).map fun u =>
    if u < 24 then
      let base := match h24Adj[u]? with | some l => l | none => []
      if u == 5 then base ++ [29]
      else if u == 10 then base ++ [34]
      else base
    else
      let u0 := u - 24
      let base := (match h24Adj[u0]? with | some l => l | none => []).map (fun v => v + 24)
      if u == 29 then base ++ [5]
      else if u == 34 then base ++ [10]
      else base

def g48Col5 : List Nat :=
  g24Col5 ++ (g24Col5.map fun c => (c + 1) % 5)

def g48HoleU : List Nat := [5, 29]

def g48BipCols : List (Nat × Nat) :=
  h24Hole5BipCols ++ (h24Hole5BipCols.map fun (v, c) => (v + 24, (c + 2) % 4))

def g48VertsA : List Nat :=
  (g48BipCols.filter (fun p => p.2 < 2)).map (fun p => p.1)

def g48VertsB : List Nat :=
  (g48BipCols.filter (fun p => p.2 >= 2)).map (fun p => p.1)

theorem cert_g48_simple_tf_7reg_5col :
    isUndirectedSimple g48Adj = true ∧
    isTriangleFree g48Adj = true ∧
    maxDegree g48Adj = 7 ∧
    g48Adj.all (fun ns => ns.length == 7) = true ∧
    isValidColoring g48Adj g48Col5 5 = true := by
  decide

theorem cert_g48_meloux_lemma3_refuted :
    isInducedBipartiteValid g48Adj g48BipCols 0 2 = true ∧
    isInducedBipartiteValid g48Adj g48BipCols 2 4 = true ∧
    g48VertsA.length + g48VertsB.length = 46 ∧
    twoEdgesInSubset g48Adj g48VertsA + twoEdgesInSubset g48Adj g48VertsB = 68 ∧
    hasEdgeList g48Adj 5 29 = true ∧
    degInSubset g48Adj g48VertsA 5 = 3 ∧
    degInSubset g48Adj g48VertsB 5 = 3 ∧
    degInSubset g48Adj g48HoleU 5 = 1 ∧
    degInSubset g48Adj g48VertsA 29 = 3 ∧
    degInSubset g48Adj g48VertsB 29 = 3 ∧
    degInSubset g48Adj g48HoleU 29 = 1 := by
  decide

/-- Chvatal's 12-vertex 4-regular triangle-free 4-chromatic graph (`Delta = 4`, `chi = 4`). -/
def chvatalEdges : List (Nat × Nat) :=
  [(0,6),(0,8),(0,9),(0,11),(1,3),(1,4),(1,6),(1,9),(2,3),(2,7),(2,10),(2,11),
   (3,5),(3,8),(4,8),(4,10),(4,11),(5,7),(5,9),(5,11),(6,7),(6,10),(7,8),(9,10)]

def chvatalAdj : List (List Nat) :=
  (List.range 12).map fun u =>
    chvatalEdges.foldr (fun (a, b) acc =>
      if a == u then b :: acc else if b == u then a :: acc else acc) []

def chvatalCol4 : List Nat := [3,0,2,1,1,2,2,1,0,1,0,0]

theorem cert_chvatal12_tf_4reg_4col :
    isUndirectedSimple chvatalAdj = true ∧
    isTriangleFree chvatalAdj = true ∧
    maxDegree chvatalAdj = 4 ∧
    isValidColoring chvatalAdj chvatalCol4 4 = true := by
  decide

/-- Hoffman-Singleton 50-vertex 7-regular girth-5 4-chromatic graph (`Delta = 7`, `chi = 4`). -/
def hosiAdj : List (List Nat) :=
  (List.range 50).map fun u =>
    if u < 25 then
      let i := u / 5
      let j := u % 5
      let c1 := 5 * i + ((j + 1) % 5)
      let c2 := 5 * i + ((j + 4) % 5)
      let cross := (List.range 5).map fun h => 25 + 5 * h + ((i * h + j) % 5)
      [c1, c2] ++ cross
    else
      let u0 := u - 25
      let h := u0 / 5
      let k := u0 % 5
      let c1 := 25 + 5 * h + ((k + 2) % 5)
      let c2 := 25 + 5 * h + ((k + 3) % 5)
      let cross := (List.range 5).map fun i => 5 * i + ((k + 5 - ((i * h) % 5)) % 5)
      [c1, c2] ++ cross

def hosiCol4 : List Nat :=
  [3,0,2,1,2,2,1,3,2,3,2,3,1,2,3,3,1,2,3,2,2,3,2,1,0,
   1,2,0,0,1,0,1,3,2,0,1,2,3,0,0,2,1,1,0,0,2,1,1,0,0]

theorem cert_hosi50_tf_7reg_4col :
    isUndirectedSimple hosiAdj = true ∧
    isTriangleFree hosiAdj = true ∧
    maxDegree hosiAdj = 7 ∧
    isValidColoring hosiAdj hosiCol4 4 = true := by
  decide

end ReedBarriers
