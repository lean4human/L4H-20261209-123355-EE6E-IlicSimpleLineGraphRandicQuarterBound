import Mathlib.Analysis.Real.Sqrt
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.LineGraph
import Mathlib.Data.Fintype.BigOperators

open scoped BigOperators

/-- The degree of a vertex, using the finite type of its neighbors. -/
private noncomputable def IlicSimpleLineGraph.degree {V : Type} [Fintype V]
    (G : SimpleGraph V) (u : V) : ℕ :=
  @SimpleGraph.degree V G u (Fintype.ofFinite _)

/-- The Randić index, summed over unordered edges using degrees in the graph itself. -/
noncomputable def IlicSimpleLineGraph.randic {V : Type} [Fintype V]
    (G : SimpleGraph V) : ℝ := by
  classical
  exact ∑ e ∈ G.edgeFinset,
    Sym2.lift ⟨fun u v : V =>
      1 / Real.sqrt ((IlicSimpleLineGraph.degree G u : ℝ) * IlicSimpleLineGraph.degree G v),
      fun u v => congrArg (fun t : ℝ => 1 / Real.sqrt t)
        (mul_comm (IlicSimpleLineGraph.degree G u : ℝ) (IlicSimpleLineGraph.degree G v))⟩ e

/-- Ilić, arXiv:2612.04870v1, page 5, Problem 3.5, second question. -/
def wishpool_target_prop : Prop :=
  ∀ (V : Type) [Fintype V] (F : SimpleGraph V),
    letI := Fintype.ofFinite F.edgeSet
    F.Connected → 2 ≤ Fintype.card F.edgeSet →
      (Fintype.card F.edgeSet : ℝ) / 4 < IlicSimpleLineGraph.randic F.lineGraph
