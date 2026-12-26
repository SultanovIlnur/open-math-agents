import OMAReductions.R_mo_504306_R2_H1_R1_H1_R1_H1_R1

-- Step: the 49 residues z i mod p are distinct, so the sum of root multiplicities over them is a
-- sum over a set of distinct values, at most the sum over all roots, i.e. the number of roots of the
-- reduced cubic, which is at most its natDegree, at most the natDegree of the cubic, at most 3.

open scoped BigOperators Polynomial

namespace OMA.Mo504306CertH3

theorem roots_count_le : OMA.R_mo_504306_R2_H1_R1_H1_R1_H1_R1.H3 := by
  intro z P p _ hinj
  classical
  set Q := P.toPoly.map (Int.castRingHom (ZMod p)) with hQ
  set g : Fin 49 → ZMod p := fun j => (z j : ZMod p) with hg
  have hsum : ∑ i, Q.roots.count (g i) = ∑ v ∈ Finset.univ.image g, Q.roots.count v := by
    rw [Finset.sum_image (fun a _ b _ h => hinj h)]
  have hdeg : P.toPoly.natDegree ≤ 3 := Polynomial.natDegree_cubic_le
  calc ∑ i, Q.roots.count (g i) = ∑ v ∈ Finset.univ.image g, Q.roots.count v := hsum
    _ ≤ ∑ v ∈ Finset.univ.image g ∪ Q.roots.toFinset, Q.roots.count v :=
        Finset.sum_le_sum_of_subset Finset.subset_union_left
    _ = Multiset.card Q.roots :=
        Multiset.sum_count_eq_card (fun a ha => Finset.mem_union_right _ (Multiset.mem_toFinset.mpr ha))
    _ ≤ Q.natDegree := Polynomial.card_roots' Q
    _ ≤ P.toPoly.natDegree := Polynomial.natDegree_map_le
    _ ≤ 3 := hdeg

end OMA.Mo504306CertH3

theorem OMA.solution : OMA.R_mo_504306_R2_H1_R1_H1_R1_H1_R1.H3 := OMA.Mo504306CertH3.roots_count_le
