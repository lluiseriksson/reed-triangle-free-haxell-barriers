namespace ReedBarriers

/-!
Constructive `Init`-only foundational definitions for triangle-free graphs,
Reed's `omega, Delta, chi` conjecture, Meloux-Haxell independent transversals,
and Szabo-Tardos extremal obstructions. Zero `Mathlib`, zero `Classical`.
-/

/-- Adjacency check on sorted/unsorted adjacency list `adj : List (List Nat)`. -/
def hasEdgeList (adj : List (List Nat)) (u v : Nat) : Bool :=
  match adj[u]? with
  | some ns => ns.contains v
  | none => false

/-- Check vertex color assignment `cols : List Nat` has `cols[u] < k` and `cols[u] != cols[v]` on all edges. -/
def isValidColoring (adj : List (List Nat)) (cols : List Nat) (k : Nat) : Bool :=
  let n := adj.length
  (cols.length == n) &&
  (cols.all (fun c => decide (c < k))) &&
  ((List.range n).all fun u =>
    match adj[u]?, cols[u]? with
    | some ns, some cu =>
        ns.all fun v =>
          match cols[v]? with
          | some cv => decide (cu != cv)
          | none => false
    | _, _ => false)

/-- Check undirected symmetry and looplessness on `adj`. -/
def isUndirectedSimple (adj : List (List Nat)) : Bool :=
  let n := adj.length
  (List.range n).all fun u =>
    match adj[u]? with
    | some ns =>
        ns.all fun v =>
          decide (v < n) && decide (u != v) && hasEdgeList adj v u
    | none => false

/-- Check triangle-freeness: no edge `(u, v)` shares a common neighbor `w`. -/
def isTriangleFree (adj : List (List Nat)) : Bool :=
  let n := adj.length
  (List.range n).all fun u =>
    match adj[u]? with
    | some nu =>
        nu.all fun v =>
          match adj[v]? with
          | some nv => !(nu.any fun w => nv.contains w)
          | none => false
    | none => false

/-- Maximum degree across vertices of `adj`. -/
def maxDegree (adj : List (List Nat)) : Nat :=
  adj.foldl (fun acc ns => Nat.max acc ns.length) 0

/-- Exact degree of vertex `u` inside a subset `subset : List Nat`. -/
def degInSubset (adj : List (List Nat)) (subset : List Nat) (u : Nat) : Nat :=
  match adj[u]? with
  | some ns => (ns.filter (fun v => subset.contains v)).length
  | none => 0

/-- Count internal edges `2 * |E(G[S])|` = sum of induced degrees inside `S`. -/
def twoEdgesInSubset (adj : List (List Nat)) (subset : List Nat) : Nat :=
  subset.foldl (fun acc u => acc + degInSubset adj subset u) 0

/-- Check whether an edge list `edges` on `n` vertices avoids all edges of `sel` inside an independent transversal candidate. -/
def isIndepSetEdges (edges : List (Nat × Nat)) (sel : List Nat) : Bool :=
  edges.all fun (u, v) => !(sel.contains u && sel.contains v)

/-- Enumerate all transversals over `parts : List (List Nat)` and return `true` iff NONE is independent. -/
def hasNoITAux (edges : List (Nat × Nat)) (parts : List (List Nat)) (chosen : List Nat) : Bool :=
  match parts with
  | [] => !isIndepSetEdges edges chosen
  | p :: ps => p.all fun v => hasNoITAux edges ps (v :: chosen)

def hasNoIT (edges : List (Nat × Nat)) (parts : List (List Nat)) : Bool :=
  hasNoITAux edges parts []

/-- Reed ceiling for triangle-free graphs (`omega = 2`): `ceil((Delta + 3)/2) = (Delta + 4) / 2`. -/
def reedTFBound (delta : Nat) : Nat :=
  (delta + 4) / 2

/-- Reed fractional ceiling (`2 * chi_f <= Delta + 3`). -/
def twoReedFracTF (delta : Nat) : Nat :=
  delta + 3

end ReedBarriers
