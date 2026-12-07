module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Kanovich, Tajana Ban Kirigin, Vivek
   Nigam, Andre Scedrov, Carolyn Talcott, "Timed Multiset Rewriting and the Verification of
   Time-Sensitive Distributed Systems", arXiv:1606.07886, https://arxiv.org/abs/1606.07886.
   Original paper copyright (c) 2016 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1606_07886.FirstOrderPTSSound
import Mathlib.Data.List.Perm.Basic

/-!
# General First-Order Lazy-Step Completeness and Soundness

This module defines executable rule-enablement, rule-step, and lazy-step checkers
(`rawFORuleEnabled`, `rawFORuleStep`, `rawFOLazyStepWith`, `rawFOLazyStep`) for arbitrary finite
first-order PTSs and proves full bidirectional equivalence (`rawFORuleEnabled_iff`,
`rawFORuleStep_iff`, `rawFOLazyStepWith_iff`, `rawFOLazyStep_iff`) against `DeltaLazyStepWith`
and `DeltaLazyStep`.
-/

public section

namespace Papers.arxiv_1606_07886

section RawFOLazyStep

variable (sig : TypedSignature) [Fintype sig.PredSym] [Fintype sig.FunSym]

private theorem list_getD_eq_getElem' {α : Type} (l : List α) {i : ℕ} (d : α) (hi : i < l.length) :
    l.getD i d = l[i]'hi := by
  simp [List.getD_eq_getElem?_getD, hi]

private theorem list_perm_filter_not_append {α : Type} (p : α → Bool) (l : List α) :
    (l.filter (fun x => !p x) ++ l.filter p).Perm l := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.filter_cons]
    cases hp : p a
    · simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true, List.cons_append]
      exact ih.cons a
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact List.Perm.trans List.perm_middle (ih.cons a)

private theorem nodup_zipIdx_lazy {α : Type} (l : List α) : l.zipIdx.Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro i j heq
  apply Fin.ext
  have hsnd := congrArg Prod.snd heq
  simp only [List.getElem_zipIdx, zero_add] at hsnd
  exact hsnd

private theorem map_fst_zipIdx_lazy {α : Type} (l : List α) : l.zipIdx.map Prod.fst = l := by
  apply List.ext_getElem (by simp)
  intro i hi _
  simp

private theorem mem_zipIdx_lazy {α : Type} (l : List α) (a : α) (b : ℕ) :
    (a, b) ∈ l.zipIdx ↔ ∃ h : b < l.length, l[b]'h = a := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨k, hk, h⟩
    have hk' : k < l.length := by simpa using hk
    simp only [List.getElem_zipIdx, zero_add, Prod.mk.injEq] at h
    rcases h with ⟨h1, rfl⟩
    exact ⟨hk', h1⟩
  · rintro ⟨hb, rfl⟩
    exact ⟨b, by simpa using hb, by simp⟩

private theorem mem_fst_of_mem_zipIdx_lazy {α : Type} {l : List α} {x : α × ℕ}
    (h : x ∈ l.zipIdx) : x.1 ∈ l := by
  have : x.1 ∈ l.zipIdx.map Prod.fst := List.mem_map.mpr ⟨x, h, rfl⟩
  simpa [map_fst_zipIdx_lazy] using this

private theorem zipIdx_filter_rem_perm {α : Type} (l : List α) (d : α) (idxs : List ℕ)
    (hnod : idxs.Nodup) (hlt : ∀ j ∈ idxs, j < l.length) :
    ((l.zipIdx.filter fun x => !(idxs.any fun u => decide (u = x.2))).map Prod.fst ++
      idxs.map fun j => l.getD j d).Perm l := by
  let pred : α × ℕ → Bool := fun x => idxs.any fun u => decide (u = x.2)
  have hpart := (list_perm_filter_not_append pred l.zipIdx).map Prod.fst
  rw [map_fst_zipIdx_lazy, List.map_append] at hpart
  have hnod1 : (l.zipIdx.filter pred).Nodup := (nodup_zipIdx_lazy l).filter _
  have hnod2 : (idxs.map fun j => (l.getD j d, j)).Nodup := by
    refine List.Nodup.map ?_ hnod
    intro a b hab
    exact congrArg Prod.snd hab
  have hmem_iff : ∀ z : α × ℕ,
      z ∈ l.zipIdx.filter pred ↔ z ∈ idxs.map fun j => (l.getD j d, j) := by
    intro ⟨a, b⟩
    simp only [List.mem_filter, mem_zipIdx_lazy, pred, List.any_eq_true, decide_eq_true_eq,
      List.mem_map]
    constructor
    · rintro ⟨⟨hb_lt, rfl⟩, ⟨u, hu, rfl⟩⟩
      exact ⟨u, hu, by rw [list_getD_eq_getElem' l d hb_lt]⟩
    · rintro ⟨j, hj, heq⟩
      have hjb : j = b := congrArg Prod.snd heq
      subst hjb
      have hj_lt : j < l.length := hlt j hj
      have hja : l.getD j d = a := congrArg Prod.fst heq
      refine ⟨⟨hj_lt, ?_⟩, ⟨j, hj, rfl⟩⟩
      rw [← list_getD_eq_getElem' l d hj_lt, hja]
  have hperm_pair : (l.zipIdx.filter pred).Perm (idxs.map fun j => (l.getD j d, j)) :=
    (List.perm_ext_iff_of_nodup hnod1 hnod2).mpr hmem_iff
  have hperm_fst := hperm_pair.map Prod.fst
  simp only [List.map_map, Function.comp_def] at hperm_fst
  exact ((List.Perm.refl _).append hperm_fst.symm).trans hpart

private theorem disjoint_time_multiset_le {sig : TypedSignature}
    {T : ℕ} {l₁ l₂ body : Multiset (TimestampedFact (GroundFact sig))}
    (hnon1 : ∀ tf ∈ l₁, tf.fact.pred ≠ sig.timePred)
    (hnon2 : ∀ tf ∈ l₂, tf.fact.pred ≠ sig.timePred)
    (hle : l₁ + l₂ ≤ ({⟨GroundFact.time sig, T⟩} : Multiset _) + body) :
    l₁ + l₂ ≤ body := by
  classical
  rw [Multiset.le_iff_count] at hle ⊢
  intro x
  have hc := hle x
  by_cases hx : x = ⟨GroundFact.time sig, T⟩
  · subst hx
    have h1 : ⟨GroundFact.time sig, T⟩ ∉ l₁ := fun hm => hnon1 _ hm rfl
    have h2 : ⟨GroundFact.time sig, T⟩ ∉ l₂ := fun hm => hnon2 _ hm rfl
    simp [Multiset.count_eq_zero.mpr h1, Multiset.count_eq_zero.mpr h2]
  · rw [Multiset.singleton_add, Multiset.count_cons_of_ne hx] at hc
    exact hc

theorem realizeFODelta_factSizeBounded [LinearOrder (GroundFact sig)] {Dmax k m : ℕ}
    (W : RawFODelta) (hW : rawFOValid sig Dmax k m W = true) :
    (realizeFODelta sig W hW).FactSizeBounded k := by
  intro tf htf
  have hprops := realizeFODelta_props sig W hW
  rw [← hprops.2.2.2, Multiset.mem_coe, List.mem_map] at htf
  rcases htf with ⟨pt, hpt, rfl⟩
  rcases (mem_realizeFOPairs_iff Dmax W pt).mp hpt with ⟨j, hj, rfl⟩
  have hbd : isBoundedFactRaw sig k (W.1.getD j (0, [])) = true := by
    rw [list_getD_eq_getElem' _ _ hj]
    exact ((rawFOValid_iff sig).mp hW).2.2.1 _ (List.getElem_mem hj)
  exact (encodeGroundFact_decodeBoundedFactRaw sig hbd).2.2

/-- Check whether instantaneous rule `r` is enabled at `(RawFOFact, timestamp)` pairs `pairs`. -/
@[expose] noncomputable def rawFORuleEnabled (k : ℕ) (r : InstantaneousRule sig)
    (pairs : List (RawFOFact × ℕ)) : Bool :=
  let T := timeOfFOPairs sig pairs
  allVarSortsInhabited sig r.varSort &&
  matchPatsBool sig k (r.consumed ++ r.preserved)
    (fun r' _ tAssign _ _ => r'.guard.all fun c => evalTimeConstraint tAssign c)
    r [] [(r.timeVar, T)] [] pairs

theorem rawFORuleEnabled_def (k : ℕ) (r : InstantaneousRule sig)
    (pairs : List (RawFOFact × ℕ)) :
    rawFORuleEnabled sig k r pairs =
      (allVarSortsInhabited sig r.varSort &&
        matchPatsBool sig k (r.consumed ++ r.preserved)
          (fun r' _ tAssign _ _ => r'.guard.all fun c => evalTimeConstraint tAssign c)
          r [] [(r.timeVar, timeOfFOPairs sig pairs)] [] pairs) := rfl

theorem rawFORuleEnabled_iff [LinearOrder (GroundFact sig)] {Dmax k m : ℕ}
    {W : RawFODelta} (hW : rawFOValid sig Dmax k m W = true)
    (r : InstantaneousRule sig) :
    rawFORuleEnabled sig k r (realizeFOPairs Dmax W) = true ↔
      r.EnabledAt (realizeFODelta sig W hW) := by
  classical
  have hprops := realizeFODelta_props sig W hW
  let S := realizeFODelta sig W hW
  let T := timeOfFOPairs sig (realizeFOPairs Dmax W)
  have hTeq : T = S.globalTime := timeOfFOPairs_eq sig hW
  let toTF : RawFOFact × ℕ → TimestampedFact (GroundFact sig) :=
    fun pt => ⟨decodeBoundedFactRaw sig k pt.1, pt.2⟩
  have hbd_pairs : ∀ pt ∈ realizeFOPairs Dmax W, isBoundedFactRaw sig k pt.1 = true := by
    intro pt hpt
    rcases (mem_realizeFOPairs_iff Dmax W pt).mp hpt with ⟨j, hj, rfl⟩
    rw [list_getD_eq_getElem' _ _ hj]
    exact ((rawFOValid_iff sig).mp hW).2.2.1 _ (List.getElem_mem hj)
  have hmult : Multiset.ofList ((realizeFOPairs Dmax W).map toTF) = S.toMultiset := hprops.2.2.2
  have hwt_pre : ∀ p ∈ r.consumed ++ r.preserved, PatternFact.WellTyped sig r.varSort p.1 := by
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact (r.consumed_valid p hp).2
    · exact (r.preserved_valid p hp).2
  rw [InstantaneousRule.enabledAt_iff]
  constructor
  · intro h
    simp only [rawFORuleEnabled, Bool.and_eq_true] at h
    obtain ⟨hinhab, hm⟩ := h
    obtain ⟨picked, tNew, binds, hlen, hnod, hmem, hcons, htcons, hbinds_wt,
      hguard, hmatch, _⟩ :=
      matchPatsBool_sound _ r (realizeFOPairs Dmax W) hbd_pairs (r.consumed ++ r.preserved)
        [] [(r.timeVar, T)] [] hwt_pre hm
    simp only [List.append_nil] at hcons hbinds_wt
    let σ := substOfEnv r.varSort hinhab binds
    let τ := lookupTime (tNew ++ [(r.timeVar, T)])
    have hσ_wt : ∀ i, GroundTerm.WellTyped sig (σ i) (r.varSort i) :=
      substOfEnv_wellTyped r.varSort hinhab hbinds_wt
    have hτ_time : τ r.timeVar = S.globalTime := by
      have hmemT : (r.timeVar, T) ∈ tNew ++ [(r.timeVar, T)] :=
        List.mem_append_right _ (List.mem_singleton_self ..)
      exact (lookupTime_eq_of_mem htcons hmemT).trans hTeq
    have hguard_ok : ∀ c ∈ r.guard, c.eval τ := by
      intro c hc
      have hc' : evalTimeConstraint (tNew ++ [(r.timeVar, T)]) c = true :=
        List.all_eq_true.mp hguard c hc
      exact (evalTimeConstraint_eq_iff τ c rfl rfl).mp hc'
    have hσ_eq : ∀ p ∈ binds, encodeGroundTerm sig (σ p.1) = p.2 :=
      substOfEnv_eq_of_mem r.varSort hinhab hcons hbinds_wt
    have hτ_eq : ∀ p ∈ tNew, τ p.1 = p.2 :=
      fun p hp => lookupTime_eq_of_mem htcons (List.mem_append_left _ hp)
    have hm' := hmatch σ τ hσ_eq hτ_eq
    let L := (realizeFOPairs Dmax W).map toTF
    have hlenL : L.length = (realizeFOPairs Dmax W).length := List.length_map _
    have hpicked_map : picked.map (fun j => L.getD j ⟨GroundFact.time sig, 0⟩) =
        InstantaneousRule.instPre σ τ (r.consumed ++ r.preserved) := by
      apply List.ext_getElem
      · simp [hlen]
      · intro i hi1 hi2
        have hi : i < (r.consumed ++ r.preserved).length := by simpa [hlen] using hi1
        obtain ⟨hj_lt, hfact_eq, htime_eq⟩ := hm' i hi
        rw [List.getElem_map]
        have hj_ltL : picked[i]'(by omega) < L.length := hlenL ▸ hj_lt
        rw [list_getD_eq_getElem' L _ hj_ltL]
        simp only [L, List.getElem_map, toTF, InstantaneousRule.getElem_instPre]
        exact TimestampedFact.ext hfact_eq htime_eq
    have hle_toMult : Multiset.ofList (InstantaneousRule.instPre σ τ r.consumed) +
        Multiset.ofList (InstantaneousRule.instPre σ τ r.preserved) ≤ S.toMultiset := by
      rw [← hmult, Multiset.coe_add, ← InstantaneousRule.instPre_append, ← hpicked_map]
      exact list_nodup_idx_map_le hnod (fun j hj => by rw [hlenL]; exact (hmem j hj).1)
    rw [S.toMultiset_eq_singleton_add] at hle_toMult
    have hnon_c : ∀ tf ∈ Multiset.ofList (InstantaneousRule.instPre σ τ r.consumed),
        tf.fact.pred ≠ sig.timePred := by
      intro tf htf
      obtain ⟨p, hp, rfl⟩ := (InstantaneousRule.mem_instPre_iff σ τ r.consumed tf).mp htf
      exact (r.consumed_valid p hp).1
    have hnon_p : ∀ tf ∈ Multiset.ofList (InstantaneousRule.instPre σ τ r.preserved),
        tf.fact.pred ≠ sig.timePred := by
      intro tf htf
      obtain ⟨p, hp, rfl⟩ := (InstantaneousRule.mem_instPre_iff σ τ r.preserved tf).mp htf
      exact (r.preserved_valid p hp).1
    have hle_body := disjoint_time_multiset_le hnon_c hnon_p hle_toMult
    let rest := S.body - Multiset.ofList (InstantaneousRule.instPre σ τ r.consumed)
    refine ⟨σ, τ, rest, hσ_wt, hτ_time, hguard_ok, ?_, ?_⟩
    · exact le_tsub_of_add_le_left hle_body
    · exact (add_tsub_cancel_of_le (le_trans (Multiset.le_add_right _ _) hle_body)).symm
  · rintro ⟨σ, τ, rest, hσ_wt, hτ_time, hguard, hp_le, hbody⟩
    have hinhab : allVarSortsInhabited sig r.varSort = true :=
      (allVarSortsInhabited_iff sig r.varSort).mpr fun i => ⟨σ i, hσ_wt i⟩
    simp only [rawFORuleEnabled, Bool.and_eq_true]
    refine ⟨hinhab, ?_⟩
    let L := (realizeFOPairs Dmax W).map toTF
    have hsub_body : Multiset.ofList (InstantaneousRule.instPre σ τ (r.consumed ++ r.preserved)) ≤
        S.body := by
      rw [InstantaneousRule.instPre_append, ← Multiset.coe_add, hbody]
      exact add_le_add le_rfl hp_le
    have hsubL : Multiset.ofList (InstantaneousRule.instPre σ τ (r.consumed ++ r.preserved)) ≤
        Multiset.ofList L := by
      dsimp only [L]; rw [hmult, S.toMultiset_eq_singleton_add]
      exact hsub_body.trans (Multiset.le_add_left _ _)
    obtain ⟨matched, _, hmlen, hmperm, hmget⟩ := exists_match_indices _ L hsubL
    have hnod_m : (matched.map Fin.val).Nodup := by
      have hnd_range := List.nodup_finRange L.length
      have hnd_app : (matched ++ _).Nodup := hmperm.nodup_iff.mpr hnd_range
      exact (List.nodup_append.mp hnd_app).1.map Fin.val_injective
    have ht_init : ∀ p ∈ [(r.timeVar, T)], τ p.1 = p.2 := by
      intro p hp
      rcases List.mem_singleton.mp hp with rfl
      exact hτ_time.trans hTeq.symm
    refine matchPatsBool_complete _ r (realizeFOPairs Dmax W) hbd_pairs σ τ
      (r.consumed ++ r.preserved) (matched.map Fin.val) [] [(r.timeVar, T)] []
      (by simp [hmlen]) hnod_m ?_ rfl (fun _ h => by cases h)
      (by simp [timeAssignConsistent_def]) ht_init ?_
    · intro i hi
      have hmi : i < matched.length := by simpa [hmlen] using hi
      have hm_lt : (matched[i]'hmi).val < L.length := (matched[i]'hmi).isLt
      have hlt_pairs : (matched[i]'hmi).val < (realizeFOPairs Dmax W).length := by
        simpa [L] using hm_lt
      have heq_tf := hmget i (by simpa using hi)
      simp only [L, List.getElem_map, InstantaneousRule.getElem_instPre, toTF] at heq_tf
      simp only [List.getElem_map]
      refine ⟨hlt_pairs, by simp, ?_, ?_⟩
      · exact congrArg TimestampedFact.fact heq_tf
      · exact congrArg TimestampedFact.time heq_tf
    · intro tNew binds hb_eq ht_eq hq_tNew _
      simp only [List.all_eq_true]
      intro c hc
      have ht_all : ∀ p ∈ tNew ++ [(r.timeVar, T)], τ p.1 = p.2 := by
        intro p hp
        rcases List.mem_append.mp hp with hp | hp
        · exact ht_eq p hp
        · exact ht_init p hp
      have htcons : timeAssignConsistent (tNew ++ [(r.timeVar, T)]) = true :=
        (timeAssignConsistent_iff _).mpr fun a ha b hb hab => by
          rw [← ht_all a ha, ← ht_all b hb, hab]
      obtain ⟨hl, hr⟩ := r.guard_vars_bound c hc
      have hτ_mem : ∀ v, (v = r.timeVar ∨
          (∃ p ∈ r.preserved, p.2 = v) ∨ (∃ p ∈ r.consumed, p.2 = v)) →
          lookupTime (tNew ++ [(r.timeVar, T)]) v = τ v := by
        intro v hv
        apply lookupTime_eq_of_mem htcons
        rcases hv with rfl | ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
        · rw [hτ_time, ← hTeq]
          exact List.mem_append_right _ (List.mem_singleton_self (r.timeVar, T))
        · exact List.mem_append_left _ (hq_tNew p (List.mem_append_right _ hp))
        · exact List.mem_append_left _ (hq_tNew p (List.mem_append_left _ hp))
      exact (evalTimeConstraint_eq_iff τ c (hτ_mem c.lhs hl) (hτ_mem c.rhs hr)).mpr (hguard c hc)

/-- Check whether instantaneous rule `r` transitions `pairs` to canonical `W₂ : RawFODelta`. -/
@[expose] noncomputable def rawFORuleStep [LinearOrder (GroundFact sig)] (Dmax k : ℕ)
    (r : InstantaneousRule sig) (pairs : List (RawFOFact × ℕ)) (W₂ : RawFODelta) : Bool :=
  let T := timeOfFOPairs sig pairs
  allVarSortsInhabited sig r.varSort &&
  matchPatsBool sig k (r.consumed ++ r.preserved)
    (fun (r', T') usedCP tAssign env ps =>
      (r'.guard.all fun c => evalTimeConstraint tAssign c) &&
      let usedC := usedCP.drop r'.preserved.length
      let remPs := (ps.zipIdx.filter fun x => !(usedC.any fun u => decide (u = x.2))).map Prod.fst
      extendEnvWithFresh sig k r' (freshVarsOfRule sig r') env fun fullEnv =>
        let createdPs := r'.created.map fun q => (substFactEnc sig q.1 fullEnv, T' + q.2)
        (createdPs.all fun pt => isBoundedFactRaw sig k pt.1) &&
        decide (deltaOfFOPairs sig Dmax k (remPs ++ createdPs) = W₂))
    (r, T) [] [(r.timeVar, T)] [] pairs

theorem rawFORuleStep_def [LinearOrder (GroundFact sig)] (Dmax k : ℕ)
    (r : InstantaneousRule sig) (pairs : List (RawFOFact × ℕ)) (W₂ : RawFODelta) :
    rawFORuleStep sig Dmax k r pairs W₂ =
      (allVarSortsInhabited sig r.varSort &&
        matchPatsBool sig k (r.consumed ++ r.preserved)
          (fun (r', T') usedCP tAssign env ps =>
            (r'.guard.all fun c => evalTimeConstraint tAssign c) &&
            let usedC := usedCP.drop r'.preserved.length
            let remPs :=
              (ps.zipIdx.filter fun x => !(usedC.any fun u => decide (u = x.2))).map Prod.fst
            extendEnvWithFresh sig k r' (freshVarsOfRule sig r') env fun fullEnv =>
              let createdPs := r'.created.map fun q => (substFactEnc sig q.1 fullEnv, T' + q.2)
              (createdPs.all fun pt => isBoundedFactRaw sig k pt.1) &&
              decide (deltaOfFOPairs sig Dmax k (remPs ++ createdPs) = W₂))
          (r, timeOfFOPairs sig pairs) [] [(r.timeVar, timeOfFOPairs sig pairs)] [] pairs) :=
  rfl

theorem rawFORuleStep_iff [LinearOrder (GroundFact sig)] {Dmax k m : ℕ}
    {W₁ : RawFODelta} (hW₁ : rawFOValid sig Dmax k m W₁ = true)
    (r : InstantaneousRule sig) (W₂ : RawFODelta) :
    rawFORuleStep sig Dmax k r (realizeFOPairs Dmax W₁) W₂ = true ↔
      ∃ S₂ : Configuration sig,
        r.AppliesTo (realizeFODelta sig W₁ hW₁) S₂ ∧
        S₂.FactSizeBounded k ∧
        toRawFODelta sig (toDeltaConfig Dmax S₂) = W₂ := by
  classical
  have hprops := realizeFODelta_props sig W₁ hW₁
  let S₁ := realizeFODelta sig W₁ hW₁
  have hsz_S₁ : S₁.FactSizeBounded k := realizeFODelta_factSizeBounded sig W₁ hW₁
  let T := timeOfFOPairs sig (realizeFOPairs Dmax W₁)
  have hTeq : T = S₁.globalTime := timeOfFOPairs_eq sig hW₁
  let toTF : RawFOFact × ℕ → TimestampedFact (GroundFact sig) :=
    fun pt => ⟨decodeBoundedFactRaw sig k pt.1, pt.2⟩
  have hbd_pairs : ∀ pt ∈ realizeFOPairs Dmax W₁, isBoundedFactRaw sig k pt.1 = true := by
    intro pt hpt
    rcases (mem_realizeFOPairs_iff Dmax W₁ pt).mp hpt with ⟨j, hj, rfl⟩
    rw [list_getD_eq_getElem' _ _ hj]
    exact ((rawFOValid_iff sig).mp hW₁).2.2.1 _ (List.getElem_mem hj)
  have hmult : Multiset.ofList ((realizeFOPairs Dmax W₁).map toTF) = S₁.toMultiset :=
    hprops.2.2.2
  have hwt_pre : ∀ p ∈ r.consumed ++ r.preserved, PatternFact.WellTyped sig r.varSort p.1 := by
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact (r.consumed_valid p hp).2
    · exact (r.preserved_valid p hp).2
  constructor
  · intro h
    simp only [rawFORuleStep, Bool.and_eq_true] at h
    obtain ⟨hinhab, hm⟩ := h
    obtain ⟨picked, tNew, binds, hlen, hnod, hmem, hcons, htcons, hbinds_wt,
      hcont, hmatch, hvars_pre⟩ :=
      matchPatsBool_sound _ (r, T) (realizeFOPairs Dmax W₁) hbd_pairs (r.consumed ++ r.preserved)
        [] [(r.timeVar, T)] [] hwt_pre hm
    simp only [List.append_nil, Bool.and_eq_true] at hcons hbinds_wt hcont
    obtain ⟨hguard, hext⟩ := hcont
    obtain ⟨extra, hcons_full, hext_body, hvars_fresh, hextra_wt⟩ :=
      extendEnvWithFresh_sound k r (freshVarsOfRule sig r) binds _ hext
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hext_body
    obtain ⟨hcreated_bd, hdelta_eq⟩ := hext_body
    let fullEnv := extra ++ binds
    let σ := substOfEnv r.varSort hinhab fullEnv
    let τ := lookupTime (tNew ++ [(r.timeVar, T)])
    have hfull_wt : ∀ p ∈ fullEnv, ∃ t : GroundTerm sig.FunSym,
        GroundTerm.WellTyped sig t (r.varSort p.1) ∧ encodeGroundTerm sig t = p.2 := by
      intro p hp
      rcases List.mem_append.mp hp with hp | hp
      · exact hextra_wt p hp
      · exact hbinds_wt p hp
    have hσ_wt : ∀ i, GroundTerm.WellTyped sig (σ i) (r.varSort i) :=
      substOfEnv_wellTyped r.varSort hinhab hfull_wt
    have hσ_eq_full : ∀ p ∈ fullEnv, encodeGroundTerm sig (σ p.1) = p.2 :=
      substOfEnv_eq_of_mem r.varSort hinhab hcons_full hfull_wt
    have hσ_eq_binds : ∀ p ∈ binds, encodeGroundTerm sig (σ p.1) = p.2 :=
      fun p hp => hσ_eq_full p (List.mem_append_right _ hp)
    have hτ_time : τ r.timeVar = S₁.globalTime := by
      have hmemT : (r.timeVar, T) ∈ tNew ++ [(r.timeVar, T)] :=
        List.mem_append_right _ (List.mem_singleton_self ..)
      exact (lookupTime_eq_of_mem htcons hmemT).trans hTeq
    have hguard_ok : ∀ c ∈ r.guard, c.eval τ := by
      intro c hc
      have hc' : evalTimeConstraint (tNew ++ [(r.timeVar, T)]) c = true :=
        List.all_eq_true.mp hguard c hc
      exact (evalTimeConstraint_eq_iff τ c rfl rfl).mp hc'
    have hτ_eq : ∀ p ∈ tNew, τ p.1 = p.2 :=
      fun p hp => lookupTime_eq_of_mem htcons (List.mem_append_left _ hp)
    have hm' := hmatch σ τ hσ_eq_binds hτ_eq
    let L := (realizeFOPairs Dmax W₁).map toTF
    have hlenL : L.length = (realizeFOPairs Dmax W₁).length := List.length_map _
    have hpicked_map : picked.map (fun j => L.getD j ⟨GroundFact.time sig, 0⟩) =
        InstantaneousRule.instPre σ τ (r.consumed ++ r.preserved) := by
      apply List.ext_getElem
      · simp [hlen]
      · intro i hi1 hi2
        have hi : i < (r.consumed ++ r.preserved).length := by simpa [hlen] using hi1
        obtain ⟨hj_lt, hfact_eq, htime_eq⟩ := hm' i hi
        rw [List.getElem_map]
        have hj_ltL : picked[i]'(by omega) < L.length := hlenL ▸ hj_lt
        rw [list_getD_eq_getElem' L _ hj_ltL]
        simp only [L, List.getElem_map, toTF, InstantaneousRule.getElem_instPre]
        exact TimestampedFact.ext hfact_eq htime_eq
    have hle_toMult : Multiset.ofList (InstantaneousRule.instPre σ τ r.consumed) +
        Multiset.ofList (InstantaneousRule.instPre σ τ r.preserved) ≤ S₁.toMultiset := by
      rw [← hmult, Multiset.coe_add, ← InstantaneousRule.instPre_append, ← hpicked_map]
      exact list_nodup_idx_map_le hnod (fun j hj => by rw [hlenL]; exact (hmem j hj).1)
    rw [S₁.toMultiset_eq_singleton_add] at hle_toMult
    have hnon_c : ∀ tf ∈ Multiset.ofList (InstantaneousRule.instPre σ τ r.consumed),
        tf.fact.pred ≠ sig.timePred := by
      intro tf htf
      obtain ⟨p, hp, rfl⟩ := (InstantaneousRule.mem_instPre_iff σ τ r.consumed tf).mp htf
      exact (r.consumed_valid p hp).1
    have hnon_p : ∀ tf ∈ Multiset.ofList (InstantaneousRule.instPre σ τ r.preserved),
        tf.fact.pred ≠ sig.timePred := by
      intro tf htf
      obtain ⟨p, hp, rfl⟩ := (InstantaneousRule.mem_instPre_iff σ τ r.preserved tf).mp htf
      exact (r.preserved_valid p hp).1
    have hle_body := disjoint_time_multiset_le hnon_c hnon_p hle_toMult
    let rest := S₁.body - Multiset.ofList (InstantaneousRule.instPre σ τ r.consumed)
    have hp_le : Multiset.ofList (InstantaneousRule.instPre σ τ r.preserved) ≤ rest :=
      le_tsub_of_add_le_left hle_body
    have hbody_eq : S₁.body = Multiset.ofList (InstantaneousRule.instPre σ τ r.consumed) + rest :=
      (add_tsub_cancel_of_le (le_trans (Multiset.le_add_right _ _) hle_body)).symm
    let S₂ : Configuration sig :=
      { globalTime := S₁.globalTime
        body := rest + Multiset.ofList (InstantaneousRule.instCreated σ S₁.globalTime r.created)
        body_nonTime := by
          intro tf htf
          rcases Multiset.mem_add.mp htf with hr' | hcr'
          · exact S₁.body_nonTime tf (by rw [hbody_eq]; exact Multiset.mem_add.mpr (Or.inr hr'))
          · obtain ⟨q, hq, rfl⟩ := (InstantaneousRule.mem_instCreated_iff σ _ r.created tf).mp hcr'
            exact (r.created_valid q hq).1
        body_wellTyped := by
          intro tf htf
          rcases Multiset.mem_add.mp htf with hr' | hcr'
          · exact S₁.body_wellTyped tf (by rw [hbody_eq]; exact Multiset.mem_add.mpr (Or.inr hr'))
          · obtain ⟨q, hq, rfl⟩ := (InstantaneousRule.mem_instCreated_iff σ _ r.created tf).mp hcr'
            exact (r.created_valid q hq).2.subst hσ_wt }
    have hap : r.AppliesTo S₁ S₂ :=
      ⟨σ, τ, rest, hσ_wt, hτ_time, hguard_ok, hp_le, hbody_eq, rfl, rfl⟩
    let createdPs := r.created.map fun q => (substFactEnc sig q.1 fullEnv, T + q.2)
    have hvars_created : ∀ v ∈ factListVars r.created, ∃ p ∈ fullEnv, p.1 = v := by
      intro v hv
      by_cases hvp : v ∈ factListVars (r.consumed ++ r.preserved)
      · obtain ⟨p, hp, rfl⟩ := hvars_pre v hvp
        exact ⟨p, List.mem_append_right _ hp, rfl⟩
      · have hvf : v ∈ freshVarsOfRule sig r := by
          rw [freshVarsOfRule_def, List.mem_filter, List.mem_dedup]
          refine ⟨hv, ?_⟩
          simp only [Bool.not_eq_true', List.any_eq_false, decide_eq_true_eq]
          exact fun x hx heq => hvp (heq ▸ hx)
        obtain ⟨e, he⟩ := hvars_fresh v hvf
        exact ⟨(v, e), List.mem_append_left _ he, rfl⟩
    have hcreated_enc : createdPs = r.created.map fun q =>
        (encodeGroundFact sig (q.1.subst σ), S₁.globalTime + q.2) := by
      refine List.map_congr_left fun q hq => ?_
      have hvq : ∀ v ∈ factVars q.1, ∃ e, (v, e) ∈ fullEnv := fun v hv => by
        obtain ⟨p, hp, rfl⟩ :=
          hvars_created v (List.mem_flatten.mpr ⟨factVars q.1, List.mem_map.mpr ⟨q, hq, rfl⟩, hv⟩)
        exact ⟨p.2, hp⟩
      rw [substFactEnc_eq hcons_full hσ_eq_full q.1 hvq, hTeq]
    have hcreated_bd_all : ∀ pt ∈ createdPs, isBoundedFactRaw sig k pt.1 = true :=
      List.all_eq_true.mp hcreated_bd
    have hcreated_sz : ∀ q ∈ r.created, (q.1.subst σ).size ≤ k := by
      intro q hq
      have hmem_c : (encodeGroundFact sig (q.1.subst σ), S₁.globalTime + q.2) ∈ createdPs := by
        rw [hcreated_enc]
        exact List.mem_map.mpr ⟨q, hq, rfl⟩
      have hbd_q := hcreated_bd_all _ hmem_c
      obtain ⟨F, _, hszF, heqF⟩ := (isBoundedFactRaw_iff sig).mp hbd_q
      have hfeq := encodeGroundFact_injective heqF
      rw [hfeq] at hszF
      exact hszF
    have hsz_S₂ : S₂.FactSizeBounded k := by
      intro tf htf
      rcases (S₂.mem_toMultiset_iff tf).mp htf with rfl | hbody
      · have h1 := hsz_S₁ ⟨GroundFact.time sig, S₁.globalTime⟩
          ((S₁.mem_toMultiset_iff _).mpr (Or.inl rfl))
        exact h1
      · rcases Multiset.mem_add.mp hbody with hr' | hcr'
        · exact hsz_S₁ tf
            ((S₁.mem_toMultiset_iff tf).mpr
              (Or.inr (by rw [hbody_eq]; exact Multiset.mem_add.mpr (Or.inr hr'))))
        · obtain ⟨q, hq, hqeq⟩ := (InstantaneousRule.mem_instCreated_iff σ _ r.created tf).mp hcr'
          rw [← hqeq]
          exact hcreated_sz q hq
    let pickedC := picked.take r.consumed.length
    let pickedP := picked.drop r.consumed.length
    have husedC_eq : picked.reverse.drop r.preserved.length = pickedC.reverse := by
      have hsp : picked = pickedC ++ pickedP := (List.take_append_drop _ _).symm
      have hlenP : pickedP.reverse.length = r.preserved.length := by
        simp [pickedP, List.length_drop, hlen]
      conv_lhs => rw [hsp, List.reverse_append, ← hlenP, List.drop_left]
    let usedC := picked.reverse.drop r.preserved.length
    let remPs := ((realizeFOPairs Dmax W₁).zipIdx.filter fun x =>
      !(usedC.any fun u => decide (u = x.2))).map Prod.fst
    have hnod_C : usedC.Nodup := by
      dsimp only [usedC]; rw [husedC_eq]
      exact List.nodup_reverse.mpr (hnod.sublist (List.take_sublist _ _))
    have hlt_C : ∀ j ∈ usedC, j < (realizeFOPairs Dmax W₁).length := by
      intro j hj
      dsimp only [usedC] at hj; rw [husedC_eq, List.mem_reverse] at hj
      exact (hmem j (List.mem_of_mem_take hj)).1
    have hperm_rem :=
      zipIdx_filter_rem_perm (realizeFOPairs Dmax W₁) ((0, []), 0) usedC hnod_C hlt_C
    have husedC_map : Multiset.ofList ((usedC.map fun j =>
        (realizeFOPairs Dmax W₁).getD j ((0, []), 0)).map toTF) =
        Multiset.ofList (InstantaneousRule.instPre σ τ r.consumed) := by
      dsimp only [usedC]; rw [husedC_eq]
      have hrev : ((pickedC.reverse.map fun j =>
            (realizeFOPairs Dmax W₁).getD j ((0, []), 0)).map toTF).Perm
          ((pickedC.map fun j => (realizeFOPairs Dmax W₁).getD j ((0, []), 0)).map toTF) := by
        simp only [List.map_map]
        exact (List.reverse_perm pickedC).map
          (fun j => toTF ((realizeFOPairs Dmax W₁).getD j ((0, []), 0)))
      rw [Multiset.coe_eq_coe.mpr hrev]
      congr 1
      have hc_len : pickedC.length = r.consumed.length := by simp [pickedC, hlen]
      apply List.ext_getElem
      · simp [hc_len]
      · intro i hi1 hi2
        have hic : i < r.consumed.length := by simpa using hi2
        have hlt_p : i < (r.consumed ++ r.preserved).length := by simp; omega
        have hi_pc : i < pickedC.length := by omega
        have hj_eq : pickedC[i]'hi_pc = picked[i]'(by rw [hlen]; exact hlt_p) :=
          List.getElem_take
        obtain ⟨hj_lt, hfact_eq, htime_eq⟩ := hm' i hlt_p
        rw [List.getElem_map, List.getElem_map, hj_eq, list_getD_eq_getElem' _ _ hj_lt]
        simp only [InstantaneousRule.getElem_instPre]
        have hc_get : (r.consumed ++ r.preserved)[i]'hlt_p = r.consumed[i]'hic :=
          List.getElem_append_left hic
        rw [hc_get] at hfact_eq htime_eq
        exact TimestampedFact.ext hfact_eq htime_eq
    have hrem_mult : Multiset.ofList (remPs.map toTF) =
        ({⟨GroundFact.time sig, S₁.globalTime⟩} : Multiset _) + rest := by
      have hm_all := Multiset.coe_eq_coe.mpr (hperm_rem.map toTF)
      rw [List.map_append, ← Multiset.coe_add] at hm_all
      change Multiset.ofList (remPs.map toTF) +
          Multiset.ofList ((usedC.map fun j =>
            (realizeFOPairs Dmax W₁).getD j ((0, []), 0)).map toTF) =
          Multiset.ofList ((realizeFOPairs Dmax W₁).map toTF) at hm_all
      rw [hmult, S₁.toMultiset_eq_singleton_add, hbody_eq, husedC_map,
        add_comm (Multiset.ofList (InstantaneousRule.instPre σ τ r.consumed)) rest,
        ← add_assoc, add_comm ({⟨GroundFact.time sig, S₁.globalTime⟩} : Multiset _) rest]
        at hm_all
      rw [add_comm rest] at hm_all
      exact add_right_cancel hm_all
    have hcreated_mult : createdPs.map toTF =
        InstantaneousRule.instCreated σ S₁.globalTime r.created := by
      rw [hcreated_enc, List.map_map]
      refine List.map_congr_left fun q hq => ?_
      simp only [Function.comp_def, toTF]
      exact TimestampedFact.ext
        (decodeBoundedFactRaw_encode sig ((r.created_valid q hq).2.subst hσ_wt) (hcreated_sz q hq))
        rfl
    have hmult_S₂ : Multiset.ofList ((remPs ++ createdPs).map toTF) = S₂.toMultiset := by
      rw [List.map_append, ← Multiset.coe_add, hrem_mult, hcreated_mult,
        S₂.toMultiset_eq_singleton_add]
      dsimp only [S₂]
      ac_rfl
    have hbd_all : ∀ pt ∈ remPs ++ createdPs, isBoundedFactRaw sig k pt.1 = true := by
      intro pt hpt
      rcases List.mem_append.mp hpt with hpt | hpt
      · simp only [remPs, List.mem_map, List.mem_filter] at hpt
        rcases hpt with ⟨⟨pair, idx⟩, ⟨hmem_zip, _⟩, rfl⟩
        exact hbd_pairs pair (mem_fst_of_mem_zipIdx_lazy hmem_zip)
      · exact hcreated_bd_all pt hpt
    have hdelta_S₂ :=
      deltaOfFOPairs_eq_toRawFODelta sig (Dmax := Dmax) S₂ hsz_S₂ (remPs ++ createdPs)
        hbd_all hmult_S₂
    exact ⟨S₂, hap, hsz_S₂, hdelta_S₂.symm.trans hdelta_eq⟩
  · rintro ⟨S₂, hap, hsz_S₂, hW₂_eq⟩
    rcases hap with ⟨σ, τ, rest, hσ_wt, hτ_time, hguard, hp_le, hbody, hS₂_gt, hS₂_body⟩
    have hinhab : allVarSortsInhabited sig r.varSort = true :=
      (allVarSortsInhabited_iff sig r.varSort).mpr fun i => ⟨σ i, hσ_wt i⟩
    simp only [rawFORuleStep, Bool.and_eq_true]
    refine ⟨hinhab, ?_⟩
    let L := (realizeFOPairs Dmax W₁).map toTF
    have hsub_body : Multiset.ofList (InstantaneousRule.instPre σ τ (r.consumed ++ r.preserved)) ≤
        S₁.body := by
      rw [InstantaneousRule.instPre_append, ← Multiset.coe_add, hbody]
      exact add_le_add le_rfl hp_le
    have hsubL : Multiset.ofList (InstantaneousRule.instPre σ τ (r.consumed ++ r.preserved)) ≤
        Multiset.ofList L := by
      dsimp only [L]; rw [hmult, S₁.toMultiset_eq_singleton_add]
      exact hsub_body.trans (Multiset.le_add_left _ _)
    obtain ⟨matched, _, hmlen, hmperm, hmget⟩ := exists_match_indices _ L hsubL
    have hnod_m : (matched.map Fin.val).Nodup := by
      have hnd_range := List.nodup_finRange L.length
      have hnd_app : (matched ++ _).Nodup := hmperm.nodup_iff.mpr hnd_range
      exact (List.nodup_append.mp hnd_app).1.map Fin.val_injective
    have ht_init : ∀ p ∈ [(r.timeVar, T)], τ p.1 = p.2 := by
      intro p hp
      rcases List.mem_singleton.mp hp with rfl
      exact hτ_time.trans hTeq.symm
    refine matchPatsBool_complete _ (r, T) (realizeFOPairs Dmax W₁) hbd_pairs σ τ
      (r.consumed ++ r.preserved) (matched.map Fin.val) [] [(r.timeVar, T)] []
      (by simp [hmlen]) hnod_m ?_ rfl (fun _ h => by cases h)
      (by simp [timeAssignConsistent_def]) ht_init ?_
    · intro i hi
      have hmi : i < matched.length := by simpa [hmlen] using hi
      have hm_lt : (matched[i]'hmi).val < L.length := (matched[i]'hmi).isLt
      have hlt_pairs : (matched[i]'hmi).val < (realizeFOPairs Dmax W₁).length := by
        simpa [L] using hm_lt
      have heq_tf := hmget i (by simpa using hi)
      simp only [L, List.getElem_map, InstantaneousRule.getElem_instPre, toTF] at heq_tf
      simp only [List.getElem_map]
      refine ⟨hlt_pairs, by simp, ?_, ?_⟩
      · exact congrArg TimestampedFact.fact heq_tf
      · exact congrArg TimestampedFact.time heq_tf
    · intro tNew binds hb_eq ht_eq hq_tNew hv_pre
      simp only [List.append_nil, Bool.and_eq_true]
      refine ⟨?_, ?_⟩
      · simp only [List.all_eq_true]
        intro c hc
        have ht_all : ∀ p ∈ tNew ++ [(r.timeVar, T)], τ p.1 = p.2 := by
          intro p hp
          rcases List.mem_append.mp hp with hp | hp
          · exact ht_eq p hp
          · exact ht_init p hp
        have htcons : timeAssignConsistent (tNew ++ [(r.timeVar, T)]) = true :=
          (timeAssignConsistent_iff _).mpr fun a ha b hb hab => by
            rw [← ht_all a ha, ← ht_all b hb, hab]
        obtain ⟨hl, hr⟩ := r.guard_vars_bound c hc
        have hτ_mem : ∀ v, (v = r.timeVar ∨
            (∃ p ∈ r.preserved, p.2 = v) ∨ (∃ p ∈ r.consumed, p.2 = v)) →
            lookupTime (tNew ++ [(r.timeVar, T)]) v = τ v := by
          intro v hv
          apply lookupTime_eq_of_mem htcons
          rcases hv with rfl | ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
          · rw [hτ_time, ← hTeq]
            exact List.mem_append_right _ (List.mem_singleton_self (r.timeVar, T))
          · exact List.mem_append_left _ (hq_tNew p (List.mem_append_right _ hp))
          · exact List.mem_append_left _ (hq_tNew p (List.mem_append_left _ hp))
        exact (evalTimeConstraint_eq_iff τ c (hτ_mem c.lhs hl) (hτ_mem c.rhs hr)).mpr (hguard c hc)
      · have hfresh_sz : ∀ v ∈ freshVarsOfRule sig r, (σ v).size ≤ k := by
          intro v hv
          rw [freshVarsOfRule_def, List.mem_filter, List.mem_dedup] at hv
          obtain ⟨q, hq_m, hvq⟩ := List.mem_flatten.mp hv.1
          obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hq_m
          have hmem_S₂ : ⟨q'.1.subst σ, S₁.globalTime + q'.2⟩ ∈ S₂.body := by
            rw [hS₂_body]
            exact Multiset.mem_add.mpr (Or.inr
              ((InstantaneousRule.mem_instCreated_iff σ S₁.globalTime r.created _).mpr
                ⟨q', hq', rfl⟩))
          have hq_sz := hsz_S₂ _ ((S₂.mem_toMultiset_iff _).mpr (Or.inr hmem_S₂))
          exact (fact_var_size_le σ q'.1 hvq).trans hq_sz
        refine extendEnvWithFresh_complete k r σ hσ_wt (freshVarsOfRule sig r) binds _
          hb_eq hfresh_sz ?_
        intro ext hext_eq hfresh_ex
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        let fullEnv := ext ++ binds
        have hfull_eq : ∀ p ∈ fullEnv, encodeGroundTerm sig (σ p.1) = p.2 := by
          intro p hp
          rcases List.mem_append.mp hp with hp | hp
          · exact hext_eq p hp
          · exact hb_eq p hp
        have hcons_full : envConsistent fullEnv = true :=
          (envConsistent_iff fullEnv).mpr fun a ha b hb hab => by
            rw [← hfull_eq a ha, ← hfull_eq b hb, hab]
        have hvars_created : ∀ v ∈ factListVars r.created, ∃ p ∈ fullEnv, p.1 = v := by
          intro v hv
          by_cases hvp : v ∈ factListVars (r.consumed ++ r.preserved)
          · obtain ⟨p, hp, rfl⟩ := hv_pre v hvp
            exact ⟨p, List.mem_append_right _ hp, rfl⟩
          · have hvf : v ∈ freshVarsOfRule sig r := by
              rw [freshVarsOfRule_def, List.mem_filter, List.mem_dedup]
              refine ⟨hv, ?_⟩
              simp only [Bool.not_eq_true', List.any_eq_false, decide_eq_true_eq]
              exact fun x hx heq => hvp (heq ▸ hx)
            obtain ⟨e, he⟩ := hfresh_ex v hvf
            exact ⟨(v, e), List.mem_append_left _ he, rfl⟩
        let createdPs := r.created.map fun q => (substFactEnc sig q.1 fullEnv, T + q.2)
        have hcreated_enc : createdPs = r.created.map fun q =>
            (encodeGroundFact sig (q.1.subst σ), S₁.globalTime + q.2) := by
          refine List.map_congr_left fun q hq => ?_
          have hvq : ∀ v ∈ factVars q.1, ∃ e, (v, e) ∈ fullEnv := fun v hv => by
            obtain ⟨p, hp, rfl⟩ :=
              hvars_created v
                (List.mem_flatten.mpr ⟨factVars q.1, List.mem_map.mpr ⟨q, hq, rfl⟩, hv⟩)
            exact ⟨p.2, hp⟩
          rw [substFactEnc_eq hcons_full hfull_eq q.1 hvq, hTeq]
        have hcreated_sz : ∀ q ∈ r.created, (q.1.subst σ).size ≤ k := by
          intro q hq
          have hmem_S₂ : ⟨q.1.subst σ, S₁.globalTime + q.2⟩ ∈ S₂.body := by
            rw [hS₂_body]
            exact Multiset.mem_add.mpr (Or.inr
              ((InstantaneousRule.mem_instCreated_iff σ S₁.globalTime r.created _).mpr
                ⟨q, hq, rfl⟩))
          exact hsz_S₂ _ ((S₂.mem_toMultiset_iff _).mpr (Or.inr hmem_S₂))
        have hcreated_bd : ∀ pt ∈ createdPs, isBoundedFactRaw sig k pt.1 = true := by
          intro pt hpt
          rw [hcreated_enc, List.mem_map] at hpt
          rcases hpt with ⟨q, hq, rfl⟩
          exact (isBoundedFactRaw_iff sig).mpr
            ⟨q.1.subst σ, (r.created_valid q hq).2.subst hσ_wt, hcreated_sz q hq, rfl⟩
        refine ⟨List.all_eq_true.mpr hcreated_bd, ?_⟩
        let picked := matched.map Fin.val
        let pickedC := picked.take r.consumed.length
        let pickedP := picked.drop r.consumed.length
        have hpicked_len : picked.length = r.consumed.length + r.preserved.length := by
          simp [picked, hmlen]
        have husedC_eq : picked.reverse.drop r.preserved.length = pickedC.reverse := by
          have hsp : picked = pickedC ++ pickedP := (List.take_append_drop _ _).symm
          have hlenP : pickedP.reverse.length = r.preserved.length := by
            simp [pickedP, List.length_drop, hpicked_len]
          conv_lhs => rw [hsp, List.reverse_append, ← hlenP, List.drop_left]
        let usedC := picked.reverse.drop r.preserved.length
        let remPs := ((realizeFOPairs Dmax W₁).zipIdx.filter fun x =>
          !(usedC.any fun u => decide (u = x.2))).map Prod.fst
        have hnod_C : usedC.Nodup := by
          dsimp only [usedC]; rw [husedC_eq]
          exact List.nodup_reverse.mpr (hnod_m.sublist (List.take_sublist _ _))
        have hlt_C : ∀ j ∈ usedC, j < (realizeFOPairs Dmax W₁).length := by
          intro j hj
          dsimp only [usedC] at hj; rw [husedC_eq, List.mem_reverse] at hj
          have hm_mem := List.mem_of_mem_take hj
          rcases List.mem_map.mp hm_mem with ⟨fi, _, rfl⟩
          simpa [L] using fi.isLt
        have hperm_rem := zipIdx_filter_rem_perm (realizeFOPairs Dmax W₁) ((0, []), 0) usedC
          hnod_C hlt_C
        have husedC_map : Multiset.ofList ((usedC.map fun j =>
            (realizeFOPairs Dmax W₁).getD j ((0, []), 0)).map toTF) =
            Multiset.ofList (InstantaneousRule.instPre σ τ r.consumed) := by
          dsimp only [usedC]; rw [husedC_eq]
          have hrev : ((pickedC.reverse.map fun j =>
                (realizeFOPairs Dmax W₁).getD j ((0, []), 0)).map toTF).Perm
              ((pickedC.map fun j => (realizeFOPairs Dmax W₁).getD j ((0, []), 0)).map toTF) := by
            simp only [List.map_map]
            exact (List.reverse_perm pickedC).map
              (fun j => toTF ((realizeFOPairs Dmax W₁).getD j ((0, []), 0)))
          rw [Multiset.coe_eq_coe.mpr hrev]
          congr 1
          have hc_len : pickedC.length = r.consumed.length := by
            simp only [pickedC, List.length_take, hpicked_len]
            omega
          apply List.ext_getElem
          · simp [hc_len]
          · intro i hi1 hi2
            have hic : i < r.consumed.length := by simpa using hi2
            have hlt_p : i < (r.consumed ++ r.preserved).length := by simp; omega
            have hi_pc : i < pickedC.length := by omega
            have hmi : i < matched.length := by rw [hmlen]; simpa using hlt_p
            have hj_eq : pickedC[i]'hi_pc = (matched[i]'hmi).val := by
              have : pickedC[i]'hi_pc = picked[i]'(by simp [hpicked_len]; omega) :=
                List.getElem_take
              rw [this]; simp [picked]
            have hm_lt : (matched[i]'hmi).val < L.length := (matched[i]'hmi).isLt
            have hlt_pairs : (matched[i]'hmi).val < (realizeFOPairs Dmax W₁).length := by
              simpa [L] using hm_lt
            have heq_tf := hmget i (by simpa using hlt_p)
            simp only [L, List.getElem_map, InstantaneousRule.getElem_instPre, toTF] at heq_tf
            rw [List.getElem_map, List.getElem_map, hj_eq, list_getD_eq_getElem' _ _ hlt_pairs]
            simp only [InstantaneousRule.getElem_instPre, toTF]
            have hc_get : (r.consumed ++ r.preserved)[i]'hlt_p = r.consumed[i]'hic :=
              List.getElem_append_left hic
            rw [hc_get] at heq_tf
            exact heq_tf
        have hrem_mult : Multiset.ofList (remPs.map toTF) =
            ({⟨GroundFact.time sig, S₁.globalTime⟩} : Multiset _) + rest := by
          have hm_all := Multiset.coe_eq_coe.mpr (hperm_rem.map toTF)
          rw [List.map_append, ← Multiset.coe_add] at hm_all
          change Multiset.ofList (remPs.map toTF) +
              Multiset.ofList ((usedC.map fun j =>
                (realizeFOPairs Dmax W₁).getD j ((0, []), 0)).map toTF) =
              Multiset.ofList ((realizeFOPairs Dmax W₁).map toTF) at hm_all
          rw [hmult, S₁.toMultiset_eq_singleton_add, hbody, husedC_map,
            add_comm (Multiset.ofList (InstantaneousRule.instPre σ τ r.consumed)) rest,
            ← add_assoc, add_comm ({⟨GroundFact.time sig, S₁.globalTime⟩} : Multiset _) rest]
            at hm_all
          rw [add_comm rest] at hm_all
          exact add_right_cancel hm_all
        have hcreated_mult : createdPs.map toTF =
            InstantaneousRule.instCreated σ S₁.globalTime r.created := by
          rw [hcreated_enc, List.map_map]
          refine List.map_congr_left fun q hq => ?_
          simp only [Function.comp_def, toTF]
          exact TimestampedFact.ext
            (decodeBoundedFactRaw_encode sig ((r.created_valid q hq).2.subst hσ_wt)
              (hcreated_sz q hq)) rfl
        have hmult_S₂ : Multiset.ofList ((remPs ++ createdPs).map toTF) = S₂.toMultiset := by
          rw [List.map_append, ← Multiset.coe_add, hrem_mult, hcreated_mult,
            S₂.toMultiset_eq_singleton_add, hS₂_gt, hS₂_body]
          ac_rfl
        have hbd_all : ∀ pt ∈ remPs ++ createdPs, isBoundedFactRaw sig k pt.1 = true := by
          intro pt hpt
          rcases List.mem_append.mp hpt with hpt | hpt
          · simp only [remPs, List.mem_map, List.mem_filter] at hpt
            rcases hpt with ⟨⟨pair, idx⟩, ⟨hmem_zip, _⟩, rfl⟩
            exact hbd_pairs pair (mem_fst_of_mem_zipIdx_lazy hmem_zip)
          · exact hcreated_bd pt hpt
        exact (deltaOfFOPairs_eq_toRawFODelta sig (Dmax := Dmax) S₂ hsz_S₂ (remPs ++ createdPs)
          hbd_all hmult_S₂).trans hW₂_eq

/-- Labelled raw lazy-time-sampling transition on `RawFODelta` for a finite rule list `rules`. -/
@[expose] noncomputable def rawFOLazyStepWith [LinearOrder (GroundFact sig)] (Dmax k : ℕ)
    (rules : List (InstantaneousRule sig)) (isTick : Bool)
    (W₁ W₂ : RawFODelta) : Bool :=
  let pairs := realizeFOPairs Dmax W₁
  if isTick then
    !(rules.any fun r => rawFORuleEnabled sig k r pairs) &&
    decide (deltaOfFOPairs sig Dmax k (tickFOPairs sig pairs) = W₂)
  else
    rules.any fun r => rawFORuleStep sig Dmax k r pairs W₂

theorem rawFOLazyStepWith_true [LinearOrder (GroundFact sig)] (Dmax k : ℕ)
    (rules : List (InstantaneousRule sig)) (W₁ W₂ : RawFODelta) :
    rawFOLazyStepWith sig Dmax k rules true W₁ W₂ =
      (!(rules.any fun r => rawFORuleEnabled sig k r (realizeFOPairs Dmax W₁)) &&
        decide (deltaOfFOPairs sig Dmax k (tickFOPairs sig (realizeFOPairs Dmax W₁)) = W₂)) :=
  rfl

theorem rawFOLazyStepWith_false [LinearOrder (GroundFact sig)] (Dmax k : ℕ)
    (rules : List (InstantaneousRule sig)) (W₁ W₂ : RawFODelta) :
    rawFOLazyStepWith sig Dmax k rules false W₁ W₂ =
      rules.any fun r => rawFORuleStep sig Dmax k r (realizeFOPairs Dmax W₁) W₂ :=
  rfl

/-- Unlabelled raw lazy-time-sampling transition on `RawFODelta` for a finite rule list `rules`. -/
@[expose] noncomputable def rawFOLazyStep [LinearOrder (GroundFact sig)] (Dmax k : ℕ)
    (rules : List (InstantaneousRule sig)) (W₁ W₂ : RawFODelta) : Bool :=
  rawFOLazyStepWith sig Dmax k rules true W₁ W₂ ||
  rawFOLazyStepWith sig Dmax k rules false W₁ W₂

theorem rawFOLazyStep_def [LinearOrder (GroundFact sig)] (Dmax k : ℕ)
    (rules : List (InstantaneousRule sig)) (W₁ W₂ : RawFODelta) :
    rawFOLazyStep sig Dmax k rules W₁ W₂ =
      (rawFOLazyStepWith sig Dmax k rules true W₁ W₂ ||
        rawFOLazyStepWith sig Dmax k rules false W₁ W₂) :=
  rfl

theorem rawFOLazyStepWith_iff [LinearOrder (GroundFact sig)] {Dmax k m : ℕ}
    {A : TimedMSR sig} {rules : List (InstantaneousRule sig)}
    (hA : A.OffsetsBounded Dmax)
    (hsz_inv : ∀ S S', S.FactSizeBounded k → A.LazyStep S S' → S'.FactSizeBounded k)
    (hA_list : ∀ r, r ∈ A.rules ↔ r ∈ rules)
    {isTick : Bool} {W₁ W₂ : RawFODelta}
    (hW₁ : rawFOValid sig Dmax k m W₁ = true)
    (hW₂ : rawFOValid sig Dmax k m W₂ = true) :
    rawFOLazyStepWith sig Dmax k rules isTick W₁ W₂ = true ↔
      DeltaLazyStepWith A Dmax isTick (ofRawFODelta sig W₁ hW₁) (ofRawFODelta sig W₂ hW₂) := by
  have hprops₁ := realizeFODelta_props sig W₁ hW₁
  let S₁ := realizeFODelta sig W₁ hW₁
  have hsz_S₁ : S₁.FactSizeBounded k := realizeFODelta_factSizeBounded sig W₁ hW₁
  have hdelta_eq_iff : ∀ S₂ : Configuration sig, S₂.FactSizeBounded k →
      (toDeltaConfig Dmax S₂ = ofRawFODelta sig W₂ hW₂ ↔
        toRawFODelta sig (toDeltaConfig Dmax S₂) = W₂) := by
    intro S₂ hsz_S₂
    constructor
    · intro h
      rw [h, toRawFODelta_ofRawFODelta sig hW₂]
    · intro h
      subst h
      exact (ofRawFODelta_toRawFODelta sig (D := toDeltaConfig Dmax S₂)
        (fun F hF => (toDeltaConfig_valid hsz_S₂).2 F hF) hW₂).symm
  constructor
  · intro h
    rw [← hprops₁.2.2.1]
    cases isTick with
    | true =>
      dsimp only [rawFOLazyStepWith] at h
      simp only [ite_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
      obtain ⟨hno_en, htick_eq⟩ := h
      have hnot_en : ¬ A.SomeInstEnabled S₁ := by
        rintro ⟨r, hr, hen⟩
        have hr' : r ∈ rules := (hA_list r).mp hr
        have hrt := (rawFORuleEnabled_iff sig hW₁ r).mpr hen
        have hany : (rules.any fun r => rawFORuleEnabled sig k r (realizeFOPairs Dmax W₁)) = true :=
          List.any_eq_true.mpr ⟨r, hr', hrt⟩
        rw [hany] at hno_en; cases hno_en
      have hlazy : A.LazyStep S₁ S₁.tick := Or.inr ⟨hnot_en, rfl⟩
      have hsz_tick : S₁.tick.FactSizeBounded k := hsz_inv S₁ S₁.tick hsz_S₁ hlazy
      obtain ⟨hbd_tick, hmult_tick⟩ := tickFOPairs_multiset sig hW₁
      have hdelta_tick := deltaOfFOPairs_eq_toRawFODelta sig (Dmax := Dmax) S₁.tick hsz_tick
        (tickFOPairs sig (realizeFOPairs Dmax W₁)) hbd_tick hmult_tick
      refine ⟨S₁, S₁.tick, hprops₁.1, rfl, ?_, hlazy, by simp⟩
      exact (hdelta_eq_iff S₁.tick hsz_tick).mpr (hdelta_tick.symm.trans htick_eq)
    | false =>
      dsimp only [rawFOLazyStepWith] at h
      simp only [Bool.false_eq_true, ite_false, List.any_eq_true] at h
      rcases h with ⟨r, hr_mem, hstep⟩
      obtain ⟨S₂, hap, hsz_S₂, hW₂_eq⟩ := (rawFORuleStep_iff sig hW₁ r W₂).mp hstep
      have hr : r ∈ A.rules := (hA_list r).mpr hr_mem
      have hlazy : A.LazyStep S₁ S₂ := Or.inl ⟨r, hr, hap⟩
      have hgt_eq : S₂.globalTime = S₁.globalTime := by
        rcases hap with ⟨_, _, _, _, _, _, _, _, heq, _⟩
        exact heq
      have hgt_iff : false = true ↔ S₁.globalTime < S₂.globalTime := by
        rw [hgt_eq]
        exact ⟨fun h => False.elim (Bool.false_ne_true h), fun h => False.elim (lt_irrefl _ h)⟩
      refine ⟨S₁, S₂, hprops₁.1, rfl, ?_, hlazy, hgt_iff⟩
      exact (hdelta_eq_iff S₂ hsz_S₂).mpr hW₂_eq
  · intro h
    rw [← hprops₁.2.2.1] at h
    obtain ⟨S₂, hfb₂, hW₂_d, hlazy, hgt⟩ := deltaLazyStepWith_lift hA hprops₁.1 h
    have hsz_S₂ : S₂.FactSizeBounded k := hsz_inv S₁ S₂ hsz_S₁ hlazy
    have hW₂_raw : toRawFODelta sig (toDeltaConfig Dmax S₂) = W₂ :=
      (hdelta_eq_iff S₂ hsz_S₂).mp hW₂_d
    cases isTick with
    | true =>
      dsimp only [rawFOLazyStepWith]
      simp only [ite_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
      have hlt : S₁.globalTime < S₂.globalTime := hgt.mp rfl
      rcases hlazy with ⟨r, _, hap⟩ | ⟨hno_en, rfl⟩
      · have hgt_eq : S₂.globalTime = S₁.globalTime := by
          rcases hap with ⟨_, _, _, _, _, _, _, _, heq, _⟩
          exact heq
        rw [hgt_eq] at hlt
        exact False.elim (lt_irrefl _ hlt)
      · refine ⟨?_, ?_⟩
        · refine Bool.eq_false_iff.mpr fun hany => hno_en ?_
          obtain ⟨r, hr_mem, hen⟩ := List.any_eq_true.mp hany
          exact ⟨r, (hA_list r).mpr hr_mem, (rawFORuleEnabled_iff sig hW₁ r).mp hen⟩
        · obtain ⟨hbd_tick, hmult_tick⟩ := tickFOPairs_multiset sig hW₁
          have hdelta_tick := deltaOfFOPairs_eq_toRawFODelta sig (Dmax := Dmax) S₁.tick hsz_S₂
            (tickFOPairs sig (realizeFOPairs Dmax W₁)) hbd_tick hmult_tick
          exact hdelta_tick.trans hW₂_raw
    | false =>
      dsimp only [rawFOLazyStepWith]
      simp only [Bool.false_eq_true, ite_false, List.any_eq_true]
      rcases hlazy with ⟨r, hr, hap⟩ | ⟨_, rfl⟩
      · exact ⟨r, (hA_list r).mp hr,
          (rawFORuleStep_iff sig hW₁ r W₂).mpr ⟨S₂, hap, hsz_S₂, hW₂_raw⟩⟩
      · exact False.elim (Bool.false_ne_true (hgt.mpr (Nat.lt_succ_self S₁.globalTime)))

theorem rawFOLazyStep_iff [LinearOrder (GroundFact sig)] {Dmax k m : ℕ}
    {A : TimedMSR sig} {rules : List (InstantaneousRule sig)}
    (hA : A.OffsetsBounded Dmax)
    (hsz_inv : ∀ S S', S.FactSizeBounded k → A.LazyStep S S' → S'.FactSizeBounded k)
    (hA_list : ∀ r, r ∈ A.rules ↔ r ∈ rules)
    {W₁ W₂ : RawFODelta}
    (hW₁ : rawFOValid sig Dmax k m W₁ = true)
    (hW₂ : rawFOValid sig Dmax k m W₂ = true) :
    rawFOLazyStep sig Dmax k rules W₁ W₂ = true ↔
      DeltaLazyStep A Dmax (ofRawFODelta sig W₁ hW₁) (ofRawFODelta sig W₂ hW₂) := by
  simp only [rawFOLazyStep, Bool.or_eq_true, deltaLazyStep_iff]
  constructor
  · rintro (h | h)
    · exact ⟨true, (rawFOLazyStepWith_iff sig hA hsz_inv hA_list hW₁ hW₂).mp h⟩
    · exact ⟨false, (rawFOLazyStepWith_iff sig hA hsz_inv hA_list hW₁ hW₂).mp h⟩
  · rintro ⟨b, hb⟩
    cases b
    · exact Or.inr ((rawFOLazyStepWith_iff sig hA hsz_inv hA_list hW₁ hW₂).mpr hb)
    · exact Or.inl ((rawFOLazyStepWith_iff sig hA hsz_inv hA_list hW₁ hW₂).mpr hb)

end RawFOLazyStep

end Papers.arxiv_1606_07886
