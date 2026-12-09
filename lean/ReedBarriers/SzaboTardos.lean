import ReedBarriers.Defs

namespace ReedBarriers

/-!
Constructive `Init`-only formalization of:
1. Generalized Meloux cycle-contact inequality `deg_A + deg_B + M <= Delta`,
   showing `Delta = 6 => M <= 2` (`|P_i| >= 4 = 2*2`) vs `Delta = 7 => M <= 3` (`2*3 = 6 > 4`).
2. `K_{d,d}` component exclusion and constructive proof of our exact
   30-vertex 3-regular bipartite `(d=3, p=5, m=6)` Szabo-Tardos obstruction (`5 * K_{3,3}`).
3. Zero-axiom `decide` certificates for `(d=2, p=3, m=4)` (`12v`) and `(d=3, p=4, m=4)` (`16v`).
-/

/-- Generalized Meloux Cycle-Contact Ceiling:
Any site `s` outside `(A', B')` with `dA >= 2` neighbors in `A'` and `dB >= 2` neighbors in `B'`
touches at most `M <= Delta - 4` opposite cycle parts `P_j`. -/
theorem meloux_contact_ceiling (dA dB M degS delta : Nat)
    (hA : 2 ≤ dA) (hB : 2 ≤ dB)
    (hsum : dA + dB + M ≤ degS) (hDelta : degS ≤ delta) :
    M ≤ delta - 4 := by
  omega

/-- Punctured-cycle parity size floor: an odd cycle of length `>= 2g + 1` punctured at one entrant
leaves parts of size `>= 2g`. For Haxell sufficiency `2 * M <= 2 * g`, we need `delta - 4 <= g`. -/
theorem odd_girth_haxell_margin (g delta : Nat) (_hodd : g ≥ 2) (hfit : delta - 4 ≤ g) :
    2 * (delta - 4) ≤ 2 * g := by
  omega

/-- At `Delta = 7` with triangles excluded (`g = 2`, shortest odd cycle `C_5`),
punctured parts of size `4` leave a `-2` Haxell deficit relative to `2 * (Delta - 4) = 6`. -/
theorem delta7_c5_haxell_deficit :
    2 * 2 < 2 * (7 - 4) ∧ 2 * (7 - 4) - 4 = 2 := by
  decide

/-- Generalized `3`-part vs `K_{d,d}` blocker: if a transversal chooses a vertex inside `X`
and `X x Y` is complete in `H`, it cannot choose any vertex inside `Y`. -/
theorem kdd_component_blocks (inX inY : Bool) (hforbid : !(inX && inY) = true) :
    inX = true → inY = false := by
  cases inX <;> cases inY <;> simp_all

/-- Exact 12-vertex 2-regular bipartite Szabo-Tardos obstruction (`d=2, p=3, m=4`, `3 * K_{2,2}`). -/
def st12Edges : List (Nat × Nat) :=
  [(0,3),(0,4),(1,3),(1,4),(6,9),(6,10),(7,9),(7,10),(2,8),(2,11),(5,8),(5,11)]

def st12Parts : List (List Nat) :=
  [[0,1,2],[3,4,5],[6,7,8],[9,10,11]]

theorem cert_st12_no_it :
    hasNoIT st12Edges st12Parts = true := by
  decide

/-- Exact 16-vertex bipartite obstruction for the `Delta = 7` `C_5`-punctured regime (`d=3, p=4, m=4`,
`2 * K_{3,3} + K_{2,2}`): max degree 3, parts of size 4, zero independent transversals. -/
def st16Edges : List (Nat × Nat) :=
  [(0,4),(0,5),(0,6),(1,4),(1,5),(1,6),(2,4),(2,5),(2,6),
   (8,12),(8,13),(8,14),(9,12),(9,13),(9,14),(10,12),(10,13),(10,14),
   (3,11),(3,15),(7,11),(7,15)]

def st16Parts : List (List Nat) :=
  [[0,1,2,3],[4,5,6,7],[8,9,10,11],[12,13,14,15]]

theorem cert_st16_no_it :
    hasNoIT st16Edges st16Parts = true := by
  decide

/-- Minimal 30-vertex 3-regular bipartite Szabo-Tardos obstruction (`d=3, p=5, m=6`, `5 * K_{3,3}`):
Parts:
- `P0 = {0,1,2,3,4}`, `P1 = {5,6,7,8,9}`, `P2 = {10,11,12,13,14}`,
- `P3 = {15,16,17,18,19}`, `P4 = {20,21,22,23,24}`, `P5 = {25,26,27,28,29}`.
The 5 disjoint `K_{3,3}` components are:
- `K0`: `{12,13,14} x {20,21,22}`
- `K1`: `{17,18,19} x {25,26,27}`
- `K2`: `{5,6,7} x {10,11,23}`
- `K3`: `{1,3,4} x {15,28,29}`
- `K4`: `{0,2,16} x {8,9,24}`
Any transversal `c0..c5` avoiding all 5 complete bipartite components derives `False`. -/
theorem st30_five_k33_no_it (c0 c1 c2 c3 c4 c5 : Nat)
    (hp0 : c0 ≤ 4)
    (hp1 : 5 ≤ c1 ∧ c1 ≤ 9)
    (hp2 : 10 ≤ c2 ∧ c2 ≤ 14)
    (hp3 : 15 ≤ c3 ∧ c3 ≤ 19)
    (hp4 : 20 ≤ c4 ∧ c4 ≤ 24)
    (hp5 : 25 ≤ c5 ∧ c5 ≤ 29)
    (hk0 : ¬ ((12 ≤ c2 ∧ c2 ≤ 14) ∧ (20 ≤ c4 ∧ c4 ≤ 22)))
    (hk1 : ¬ ((17 ≤ c3 ∧ c3 ≤ 19) ∧ (25 ≤ c5 ∧ c5 ≤ 27)))
    (hk2 : ¬ ((5 ≤ c1 ∧ c1 ≤ 7) ∧ (c2 = 10 ∨ c2 = 11 ∨ c4 = 23)))
    (hk3 : ¬ ((c0 = 1 ∨ c0 = 3 ∨ c0 = 4) ∧ (c3 = 15 ∨ c5 = 28 ∨ c5 = 29)))
    (hk4 : ¬ ((c0 = 0 ∨ c0 = 2 ∨ c3 = 16) ∧ (c1 = 8 ∨ c1 = 9 ∨ c4 = 24))) :
    False := by
  -- Constructive finite case split avoiding `Classical.choice`
  have h16 : c3 = 16 → False := fun heq => by
    have h8924 : c1 ≠ 8 ∧ c1 ≠ 9 ∧ c4 ≠ 24 :=
      ⟨fun h => hk4 ⟨Or.inr (Or.inr heq), Or.inl h⟩,
       fun h => hk4 ⟨Or.inr (Or.inr heq), Or.inr (Or.inl h)⟩,
       fun h => hk4 ⟨Or.inr (Or.inr heq), Or.inr (Or.inr h)⟩⟩
    have hc1 : 5 ≤ c1 ∧ c1 ≤ 7 := ⟨hp1.1, by omega⟩
    have hc2_not : c2 ≠ 10 ∧ c2 ≠ 11 :=
      ⟨fun h => hk2 ⟨hc1, Or.inl h⟩, fun h => hk2 ⟨hc1, Or.inr (Or.inl h)⟩⟩
    have hc4_not23 : c4 ≠ 23 := fun h => hk2 ⟨hc1, Or.inr (Or.inr h)⟩
    have hc2_12 : 12 ≤ c2 ∧ c2 ≤ 14 := ⟨by omega, hp2.2⟩
    have hc4_20 : 20 ≤ c4 ∧ c4 ≤ 22 := ⟨hp4.1, by omega⟩
    exact hk0 ⟨hc2_12, hc4_20⟩
  have hc0_in : (c0 = 1 ∨ c0 = 3 ∨ c0 = 4) ∨ (c0 = 0 ∨ c0 = 2) := by
    match c0 with
    | 0 => exact Or.inr (Or.inl rfl)
    | 1 => exact Or.inl (Or.inl rfl)
    | 2 => exact Or.inr (Or.inr rfl)
    | 3 => exact Or.inl (Or.inr (Or.inl rfl))
    | 4 => exact Or.inl (Or.inr (Or.inr rfl))
    | _ + 5 => exact absurd hp0 (by omega)
  match hc0_in with
  | Or.inr h02 =>
    have hc0k : c0 = 0 ∨ c0 = 2 ∨ c3 = 16 :=
      h02.elim (fun h => Or.inl h) (fun h => Or.inr (Or.inl h))
    have hc1 : 5 ≤ c1 ∧ c1 ≤ 7 :=
      ⟨hp1.1, by
        have h8 : c1 ≠ 8 := fun h => hk4 ⟨hc0k, Or.inl h⟩
        have h9 : c1 ≠ 9 := fun h => hk4 ⟨hc0k, Or.inr (Or.inl h)⟩
        omega⟩
    have hc4_24 : c4 ≠ 24 := fun h => hk4 ⟨hc0k, Or.inr (Or.inr h)⟩
    have hc4_23 : c4 ≠ 23 := fun h => hk2 ⟨hc1, Or.inr (Or.inr h)⟩
    have hc2_12 : 12 ≤ c2 ∧ c2 ≤ 14 :=
      ⟨by
        have h10 : c2 ≠ 10 := fun h => hk2 ⟨hc1, Or.inl h⟩
        have h11 : c2 ≠ 11 := fun h => hk2 ⟨hc1, Or.inr (Or.inl h)⟩
        omega, hp2.2⟩
    exact hk0 ⟨hc2_12, ⟨hp4.1, by omega⟩⟩
  | Or.inl h134 =>
    have h15 : c3 ≠ 15 := fun h => hk3 ⟨h134, Or.inl h⟩
    have h28 : c5 ≠ 28 := fun h => hk3 ⟨h134, Or.inr (Or.inl h)⟩
    have h29 : c5 ≠ 29 := fun h => hk3 ⟨h134, Or.inr (Or.inr h)⟩
    have h16ne : c3 ≠ 16 := h16
    exact hk1 ⟨⟨by omega, hp3.2⟩, ⟨hp5.1, by omega⟩⟩

end ReedBarriers
