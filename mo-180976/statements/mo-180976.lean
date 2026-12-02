import Mathlib

/-!
# Multiplicities of weighted graph Laplacian cofactors

Source: https://mathoverflow.net/questions/180976
Credit: @balacccpbule-ux (Afires, project initiation and research coordination).

The graph is simple and biconnected. Relabel the vertex removed for the principal
cofactor as 0, and choose one of its incident edges, from 0 to p.succ. Both choices
are arbitrary. Weights 1,...,N are encoded by adding 1 to a member of Fin N.
Every undirected edge occurs once. Distinct assignments remain distinct even if
an automorphism identifies them. The answer groups assignments by the weights
on the other edges. Each group contributes an explicit arithmetic progression,
and a divisibility test gives the multiplicity of an arbitrary integer t.
-/

namespace OMA.S_mo_180976

open Finset Matrix

/-- Endpoints in increasing order, omitting the distinguished edge. -/
abbrev Other {n : ℕ} (G : SimpleGraph (Fin (n+1))) (p : Fin n) :=
  {e : Fin (n+1) × Fin (n+1) // e.1 < e.2 ∧ G.Adj e.1 e.2 ∧ e ≠ (0, p.succ)}

/-- A reduced incidence column, with the root coordinate removed. -/
def inc {n : ℕ} (e : Fin (n+1) × Fin (n+1)) (i : Fin n) : ℤ :=
  (if i.succ = e.1 then 1 else 0) - (if i.succ = e.2 then 1 else 0)

/-- Sum of the weighted incidence outer products of all remaining edges. -/
noncomputable def base {n N : ℕ} (G : SimpleGraph (Fin (n+1))) (p : Fin n)
    (z : Other G p → Fin N) : Matrix (Fin n) (Fin n) ℤ := by
  classical
  exact Matrix.of fun i j => ∑ e : Other G p, ((z e).val + 1 : ℤ) * inc e.val i * inc e.val j

/-- The edge joining the root to p contributes just x to diagonal entry (p,p). -/
def withEdge {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (p : Fin n) (x : ℤ) :
    Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => M i j + if i = p ∧ j = p then x else 0

abbrev Assignment {n : ℕ} (G : SimpleGraph (Fin (n+1))) (p : Fin n) (N : ℕ) :=
  (Other G p → Fin N) × Fin N

noncomputable def cofactor {n N : ℕ} (G : SimpleGraph (Fin (n+1))) (p : Fin n)
    (w : Assignment G p N) : ℤ :=
  (withEdge (base G p w.1) p (w.2.val + 1)).det

/-- Number of occurrences of t in a+s, ..., a+Ns, including the constant case. -/
def hits (N : ℕ) (a s t : ℤ) : ℕ :=
  if s = 0 then (if t = a then N else 0)
  else if s ∣ t-a ∧ 1 ≤ (t-a)/s ∧ (t-a)/s ≤ (N : ℤ) then 1 else 0

noncomputable def frequency {n : ℕ} (N : ℕ) (G : SimpleGraph (Fin (n+1)))
    (p : Fin n) (t : ℤ) : ℕ := by
  classical
  exact ∑ z : Other G p → Fin N,
    let M := base G p z
    hits N M.det ((withEdge M p 1).det - M.det) t

theorem main : ∀ (n N : ℕ) (G : SimpleGraph (Fin (n+1))) [DecidableRel G.Adj] (p : Fin n),
    2 ≤ n → 0 < N → G.Connected →
    (∀ v : Fin (n+1), (G.induce {u | u ≠ v}).Connected) → G.Adj 0 p.succ →
    (∀ t : ℤ, Nat.card {w : Assignment G p N // cofactor G p w = t} = frequency N G p t) ∧
    (∀ t : ℤ, (∃ w : Assignment G p N, cofactor G p w = t) ↔ 0 < frequency N G p t) ∧
    (∑ t ∈ (Finset.univ : Finset (Assignment G p N)).image (cofactor G p),
        frequency N G p t) = N ^ (Nat.card (Other G p) + 1) := by
  sorry

end OMA.S_mo_180976
