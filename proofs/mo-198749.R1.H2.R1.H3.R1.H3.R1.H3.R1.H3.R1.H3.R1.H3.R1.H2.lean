import OMAReductions.R_mo_198749_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1

-- Step: a breadth-first tree. For each i < n pick a shortest word W i reaching i (Nat.find on the
-- length). Let ldist i be its length and lpar i the value of its tail. For i ≠ 0 the word is
-- nonempty, so ta or tc maps the parent to i, and the tail is a shorter word for the parent, so
-- the parent's distance is smaller. All word values stay below n because ta and tc do.

namespace OMA.Mo198749Bfs

def F (ta tc : ℕ → ℕ) (w : List Bool) : ℕ :=
  w.foldr (fun bit acc => if bit then tc acc else ta acc) 0

theorem F_cons (ta tc : ℕ → ℕ) (b : Bool) (w : List Bool) :
    F ta tc (b :: w) = if b then tc (F ta tc w) else ta (F ta tc w) := rfl

theorem F_lt (n : ℕ) (ta tc : ℕ → ℕ) (hn : 0 < n) (hta : ∀ i < n, ta i < n)
    (htc : ∀ i < n, tc i < n) : ∀ w, F ta tc w < n := by
  intro w
  induction w with
  | nil => exact hn
  | cons b w ih =>
    rw [F_cons]
    cases b
    · exact hta _ ih
    · exact htc _ ih

theorem main2 : ∀ (n : ℕ) (ta tc : ℕ → ℕ),
    0 < n →
    (∀ i < n, ta i < n) →
    (∀ i < n, tc i < n) →
    (∀ i < n, ∃ w : List Bool,
      w.foldr (fun bit acc => if bit then tc acc else ta acc) 0 = i) →
    ∃ (ldist lpar : List ℕ),
      ldist.length = n ∧ lpar.length = n ∧
      ldist.getD 0 0 = 0 ∧
      ∀ i < n, i ≠ 0 →
        let pi := lpar.getD i 0
        pi < n ∧ ldist.getD pi 0 < ldist.getD i 0 ∧ (ta pi = i ∨ tc pi = i) := by
  intro n ta tc hn hta htc hreach
  classical
  have hmin : ∀ i, i < n → ∃ w : List Bool, F ta tc w = i ∧
      ∀ w' : List Bool, F ta tc w' = i → w.length ≤ w'.length := by
    intro i hi
    obtain ⟨w0, hw0⟩ := hreach i hi
    have hP : ∃ m, ∃ w : List Bool, w.length = m ∧ F ta tc w = i := ⟨w0.length, w0, rfl, hw0⟩
    obtain ⟨w, hwl, hwi⟩ := Nat.find_spec hP
    refine ⟨w, hwi, fun w' hw' => ?_⟩
    rw [hwl]
    exact Nat.find_min' hP ⟨w', rfl, hw'⟩
  choose W hW hWmin using hmin
  let d : ℕ → ℕ := fun i => if h : i < n then (W i h).length else 0
  let p : ℕ → ℕ := fun i => if h : i < n then F ta tc (W i h).tail else 0
  have gd : ∀ f : ℕ → ℕ, ∀ i < n, ((List.range n).map f).getD i 0 = f i := by
    intro f i hi
    simp [List.getD_eq_getElem?_getD, hi]
  refine ⟨(List.range n).map d, (List.range n).map p, by simp, by simp, ?_, ?_⟩
  · rw [gd d 0 hn]
    simp only [d, dif_pos hn]
    have := hWmin 0 hn [] rfl
    simp at this
    simp [this]
  · intro i hi hi0
    dsimp only
    rw [gd p i hi, gd d i hi]
    have hpi : p i = F ta tc (W i hi).tail := by simp only [p, dif_pos hi]
    have hdi : d i = (W i hi).length := by simp only [d, dif_pos hi]
    have hplt : p i < n := by rw [hpi]; exact F_lt n ta tc hn hta htc _
    rw [gd d (p i) hplt, hdi]
    have hwF := hW i hi
    generalize hw : W i hi = w at hwF hpi
    cases w with
    | nil =>
      exfalso
      exact hi0 hwF.symm
    | cons b w' =>
      simp only [List.tail_cons] at hpi
      refine ⟨hplt, ?_, ?_⟩
      · have hdp : d (p i) = (W (p i) hplt).length := by simp only [d, dif_pos hplt]
        rw [hdp]
        have := hWmin (p i) hplt w' hpi.symm
        simp only [List.length_cons]
        omega
      · rw [F_cons] at hwF
        rw [hpi]
        cases b
        · left; exact hwF
        · right; exact hwF

end OMA.Mo198749Bfs

theorem OMA.solution : OMA.R_mo_198749_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2 := OMA.Mo198749Bfs.main2
