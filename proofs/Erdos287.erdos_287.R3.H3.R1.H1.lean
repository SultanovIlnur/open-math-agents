import OMAReductions.R_Erdos287_erdos_287_R3_H3_R1

-- Step Erdos287.erdos_287.R3.H3.R1.H1: for each B in [38, 338] an explicit x (found by a computer search)
-- such that x and x + 1 each have a prime factor p with B < p (K + 1) and Σ_{j ≤ K} lcm(1..K) / j < p, K ≤ 4.

theorem OMA.solution : OMA.R_Erdos287_erdos_287_R3_H3_R1.H1 := by
  intro B h1 h2 _
  interval_cases B
  · refine ⟨37, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨37, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨19, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨38, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨19, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨13, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨38, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨19, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨13, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨38, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨19, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨13, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨38, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨19, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨13, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨38, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨19, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨13, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨38, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨19, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨13, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨38, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨19, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨13, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨38, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨19, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨13, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨46, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨23, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨47, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨46, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨23, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨47, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨46, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨23, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨47, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨46, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨23, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨47, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨46, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨23, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨47, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨46, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨23, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨47, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨46, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨23, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨47, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨46, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨23, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨47, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨46, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨23, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨47, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨46, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨23, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨47, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨46, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨23, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨47, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨57, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨19, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨29, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨58, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨29, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨59, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨58, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨29, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨59, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨58, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨29, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨59, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨61, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨61, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨31, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨61, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨61, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨31, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨61, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨61, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨31, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨61, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨61, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨31, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨61, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨61, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨31, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨61, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨61, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨31, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨61, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨61, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨31, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨61, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨61, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨31, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨61, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨61, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨31, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨61, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨61, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨31, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨61, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨61, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨31, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨61, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨61, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨31, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨73, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨73, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨37, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨73, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨73, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨37, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨73, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨73, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨37, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨73, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨73, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨37, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨73, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨73, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨37, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨73, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨73, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨37, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨73, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨73, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨37, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨73, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨73, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨37, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨73, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨73, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨37, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨82, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨41, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨83, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨82, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨41, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨83, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨82, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨41, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨83, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨82, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨41, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨83, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨86, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨43, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨29, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨86, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨43, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨29, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨86, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨43, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨29, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨86, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨43, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨29, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨86, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨43, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨29, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨86, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨43, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨29, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨86, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨43, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨29, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨93, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨31, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨47, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨93, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨31, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨47, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨93, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨31, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨47, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨93, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨31, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨47, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨93, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨31, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨47, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨93, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨31, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨47, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨93, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨31, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨47, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨93, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨31, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨47, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨93, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨31, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨47, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨93, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨31, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨47, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨93, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨31, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨47, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨93, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨31, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨47, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨93, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨31, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨47, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨106, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨53, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨107, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨106, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨53, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨107, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨106, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨53, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨107, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨106, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨53, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨107, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨106, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨53, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨107, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨106, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨53, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨107, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨106, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨53, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨107, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨106, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨53, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨107, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨106, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨53, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨107, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨106, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨53, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨107, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨106, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨53, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨107, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨106, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨53, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨107, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨106, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨53, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨107, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨106, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨53, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨107, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨106, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨53, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨107, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨106, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨53, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨107, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨122, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨61, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨41, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨123, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨41, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨31, 4, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨123, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨41, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨31, 4, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨123, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨41, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨31, 4, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨123, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨41, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨31, 4, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨123, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨41, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨31, 4, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨123, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨41, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨31, 4, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨123, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨41, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨31, 4, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨123, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨41, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨31, 4, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨123, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨41, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨31, 4, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨123, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨41, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨31, 4, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨123, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨41, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨31, 4, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨123, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨41, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨31, 4, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨123, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨41, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨31, 4, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨123, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨41, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨31, 4, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨123, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨41, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨31, 4, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨123, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨41, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨31, 4, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨123, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨41, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨31, 4, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨123, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨41, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨31, 4, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨141, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨47, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨71, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨141, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨47, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨71, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨141, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨47, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨71, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨141, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨47, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨71, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨141, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨47, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨71, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨141, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨47, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨71, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨141, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨47, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨71, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨148, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨37, 4, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨149, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨148, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨37, 4, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨149, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨148, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨37, 4, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨149, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨148, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨37, 4, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨149, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨148, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨37, 4, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨149, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨148, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨37, 4, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨149, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨148, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨37, 4, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨149, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨148, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨37, 4, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨149, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨148, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨37, 4, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨149, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨157, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨157, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨79, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨158, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨79, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨53, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨158, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨79, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨53, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨158, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨79, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨53, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨158, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨79, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨53, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨158, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨79, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨53, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨163, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨163, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨41, 4, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨163, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨163, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨41, 4, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨163, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨163, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨41, 4, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨166, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨83, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨167, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨166, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨83, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨167, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨166, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨83, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨167, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨166, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨83, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨167, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨166, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨83, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨167, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨166, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨83, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨167, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨172, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨43, 4, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨173, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨172, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨43, 4, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨173, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨172, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨43, 4, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨173, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨172, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨43, 4, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨173, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨172, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨43, 4, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨173, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨177, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨59, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨89, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨178, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨89, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨179, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨178, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨89, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨179, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨178, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨89, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨179, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨178, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨89, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨179, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨178, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨89, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨179, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨178, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨89, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨179, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨178, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨89, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨179, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨178, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨89, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨179, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨178, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨89, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨179, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨178, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨89, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨179, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨178, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨89, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨179, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨178, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨89, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨179, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨178, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨89, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨179, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨178, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨89, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨179, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨178, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨89, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨179, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨193, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨193, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨97, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨193, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨193, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨97, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨193, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨193, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨97, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨193, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨193, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨97, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨193, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨193, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨97, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨193, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨193, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨97, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨193, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨193, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨97, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨193, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨193, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨97, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨201, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨67, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨101, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨201, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨67, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨101, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨201, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨67, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨101, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨201, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨67, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨101, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨201, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨67, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨101, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨201, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨67, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨101, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨201, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨67, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨101, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨201, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨67, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨101, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨201, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨67, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨101, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨201, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨67, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨101, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨211, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨211, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨53, 4, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨212, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨53, 4, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨71, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨213, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨71, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨107, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨213, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨71, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨107, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨213, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨71, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨107, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨213, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨71, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨107, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨213, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨71, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨107, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨218, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨109, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨73, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨218, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨109, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨73, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨218, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨109, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨73, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨218, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨109, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨73, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨218, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨109, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨73, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨218, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨109, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨73, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨218, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨109, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨73, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨218, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨109, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨73, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨226, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨113, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨227, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨226, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨113, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨227, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨226, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨113, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨227, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨226, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨113, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨227, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨226, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨113, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨227, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨226, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨113, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨227, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨226, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨113, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨227, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨226, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨113, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨227, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨226, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨113, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨227, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨226, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨113, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨227, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨236, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨59, 4, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨79, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨236, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨59, 4, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨79, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨236, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨59, 4, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨79, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨236, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨59, 4, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨79, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨236, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨59, 4, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨79, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨236, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨59, 4, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨79, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨236, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨59, 4, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨79, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨236, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨59, 4, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨79, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨236, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨59, 4, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨79, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨236, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨59, 4, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨79, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨236, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨59, 4, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨79, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨236, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨59, 4, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨79, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨236, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨59, 4, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨79, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨236, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨59, 4, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨79, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨236, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨59, 4, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨79, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨236, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨59, 4, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨79, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨236, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨59, 4, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨79, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨236, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨59, 4, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨79, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨236, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨59, 4, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨79, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨236, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨59, 4, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨79, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨236, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨59, 4, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨79, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨236, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨59, 4, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨79, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨236, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨59, 4, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨79, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨236, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨59, 4, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨79, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨236, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨59, 4, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨79, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨236, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨59, 4, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨79, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨262, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨131, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨263, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨262, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨131, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨263, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨262, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨131, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨263, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨262, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨131, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨263, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨262, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨131, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨263, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨267, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨89, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨67, 4, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨268, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨67, 4, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨269, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨268, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨67, 4, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨269, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨268, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨67, 4, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨269, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨268, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨67, 4, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨269, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨268, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨67, 4, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨269, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨268, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨67, 4, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨269, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨268, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨67, 4, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨269, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨268, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨67, 4, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨269, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨268, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨67, 4, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨269, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨277, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨277, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨139, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨277, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨277, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨139, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨277, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨277, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨139, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨277, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨277, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨139, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨277, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨277, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨139, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨277, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨277, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨139, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨283, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨283, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨71, 4, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨283, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨283, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨71, 4, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨283, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨283, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨71, 4, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨283, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨283, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨71, 4, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨283, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨283, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨71, 4, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨283, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨283, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨71, 4, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨283, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨283, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨71, 4, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨283, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨283, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨71, 4, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨291, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨97, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨73, 4, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨292, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨73, 4, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨293, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨292, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨73, 4, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨293, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨292, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨73, 4, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨293, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨292, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨73, 4, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨293, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨292, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨73, 4, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨293, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨292, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨73, 4, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨293, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨292, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨73, 4, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨293, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨292, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨73, 4, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨293, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨292, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨73, 4, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨293, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨292, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨73, 4, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨293, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨302, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨151, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨101, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨302, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨151, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨101, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨302, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨151, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨101, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨302, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨151, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨101, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨302, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨151, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨101, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨302, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨151, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨101, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨302, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨151, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨101, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨302, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨151, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨101, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨302, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨151, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨101, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨302, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨151, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨101, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨302, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨151, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨101, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨313, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨313, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨157, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨313, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨313, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨157, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨313, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨313, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨157, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨316, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨79, 4, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨317, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨316, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨79, 4, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨317, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨316, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨79, 4, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨317, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨316, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨79, 4, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨317, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨316, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨79, 4, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨317, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨316, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨79, 4, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨317, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨316, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨79, 4, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨317, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨316, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨79, 4, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨317, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨316, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨79, 4, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨317, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨316, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨79, 4, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨317, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨326, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨163, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨109, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨326, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨163, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨109, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨326, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨163, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨109, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨326, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨163, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨109, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨326, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨163, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨109, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨331, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨331, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨83, 4, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨331, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨331, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨83, 4, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨331, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨331, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨83, 4, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨331, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨331, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨83, 4, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨331, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨331, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨83, 4, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨331, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨331, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨83, 4, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
  · refine ⟨331, by norm_num, by norm_num, ?_⟩
    rintro n (rfl | rfl)
    · exact ⟨331, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨83, 4, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide⟩
