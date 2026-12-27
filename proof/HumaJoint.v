(* Per-lane obligations for the full Sv32 checker. *)
From Coq Require Import List Lia Arith.
From Huma Require Import HumaGuard HumaChecker HumaSelectedChecker
  HumaSettled HumaLaneSettled HumaReadDecode HumaIdle
  HumaGprChecker HumaReadPins HumaStoreChecker HumaLoadChecker
  HumaPcChecker HumaCsrBank HumaFetchChecker HumaWalkChecker HumaFence.
From Huma Require HumaWbBank.
Local Opaque observer_decls generated_decls.
Local Open Scope nat_scope.

Record LaneContract (s : Sample) : Prop := {
  operands : read_binding s;
  prior_slots : exists irq pre post rat older, dut_reads s irq pre post rat older;
  writeback : HumaWbBank.retirement s;
  stores : store_contract s;
  loads : load_contract s;
  successor : npc_contract s;
  privilege : csr_contract s;
  instruction : fetch_contract s;
  translation : walk_contract s;
  ordering : fence_contract s
}.

Lemma lane_guards children inputs registers s :
  generated_sample children inputs registers s -> LaneContract s -> HumaAllGuarded s.
Proof.
  intros Run [Binding [irq [pre [post [rat [older History]]]]] Wr St Ld Pc Cs Fe Walk Fence] i Bound.
  pose proof (read_decode_contract s Binding _ _ _ Run irq pre post rat older Fe History) as Rd.
  pose proof (sample_source_settled _ _ _ _ Run) as Rs.
  pose proof (sample_wb_settled _ _ _ _ Run) as Ws.
  pose proof (sample_walk_settled _ _ _ _ Run) as Stable.
  destruct (le_dec 67 i) as [W|W].
  { destruct (sample_cases _ _ _ _ Run) as [Live|Idle]; [|exact (Idle i Bound)].
    exact (wb_guards s i Ws (HumaWbBank.reporting_contract _ _ _ _ Run Live Wr) ltac:(lia)). }
  destruct (le_dec 62 i) as [R|R].
  { exact (source_guards s i Rs Rd ltac:(lia)). }
  destruct (le_dec 25 i) as [C|C].
  { exact (csr_guards s i Cs ltac:(lia)). }
  destruct (le_dec 24 i) as [P|P].
  { replace i with 24 by lia. exact (npc_from_contract s Pc). }
  destruct (le_dec 17 i) as [M|M].
  { destruct (store_guarded s St) as [S18 [S21 [S22 S23]]].
    destruct (load_guarded s Ld) as [L17 [L19 L20]].
    assert (i = 17 \/ i = 18 \/ i = 19 \/ i = 20 \/ i = 21 \/ i = 22 \/ i = 23) by lia.
    destruct H as [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]; assumption. }
  destruct (le_dec 12 i) as [F|F].
  { exact (fence_guards s i Fence ltac:(lia)). }
  destruct (le_dec 2 i), (le_dec i 9).
  - exact (walk_guarded s i Stable Walk ltac:(lia)).
  - exact (fetch_guards s i Fe ltac:(lia)).
  - exact (fetch_guards s i Fe ltac:(lia)).
  - lia.
Qed.

Theorem lane_assertions children inputs registers s :
  generated_sample children inputs registers s ->
  (reporting s -> LaneContract s) -> generated_asserts s.
Proof.
  intros Run Inv. apply (sample_checker_bridge _ _ _ _ Run).
  destruct (sample_cases _ _ _ _ Run) as [Active|Idle].
  - exact (lane_guards _ _ _ s Run (Inv Active)).
  - exact Idle.
Qed.
Print Assumptions lane_assertions.

Theorem trace_assertions children init inputs trace k :
  generated_legal_trace children init inputs trace k ->
  (forall j, j <= k -> reporting (trace j) -> LaneContract (trace j)) ->
  forall j, j <= k -> generated_asserts (trace j).
Proof.
  intros [_ [_ T]] Inv j Le. destruct (T j Le) as [_ [Run _]].
  exact (lane_assertions _ _ _ _ Run (Inv j Le)).
Qed.
Print Assumptions trace_assertions.
