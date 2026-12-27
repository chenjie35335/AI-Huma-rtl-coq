From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect HumaDutBus
  HumaDutInput HumaDutSlots HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2
  HumaDutSlotsBank3 HumaDutSlotsBank4 HumaDutRetire HumaDutWbBase.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutLoadCore HumaDutReadZero HumaDutEdge
 HumaDutEdgeRetire HumaDutReadLanes HumaDutRobDoneBase HumaDutTrapAgreement.
Import Bus LoadLogic ReadZero Pack Select.
From Huma Require Import HumaDutStateNextPlan HumaDutStateNextBase HumaDutStateNextStep
 HumaDutCapture HumaDutCapture1 HumaDutDest HumaDutDestTrace HumaDutPrfBank HumaDutPrfPort
 HumaDutPrf HumaDutPrfEdge HumaDutPrfUpdate HumaDutPrfHistory LatestVisibleWrite.
From Huma Require Import HumaDutStateNextCondition HumaDutStateNextHistory.
From Huma Require Import HumaDutStateNextTag HumaDutPc HumaDutStateNextMap.
From Huma Require HumaStoreChecker.
From Huma Require Import HumaDutStateNextBundlePins.
From Huma Require Import HumaDutSpecArch HumaDutSpecRetire HumaDutStateNextBundle HumaDutStateNextTimeline HumaDutMatchDecodeBus HumaDutMatchFtqLogic.
Module SpecFlush.
Import StateNextRat StateNextBundlePins StateNextBundle.
Section Run.
Variables d st:State.
Hypothesis H:observed d st.
Lemma extract r k : rd d st 2 = value 1 1 -> 0<=r<32 ->
  nth_error (blocks 5 0) (Z.to_nat (31-r)) = Some k -> rename st r = word st k.
Proof.
  intros R K A.
  destruct (grouped_tree d st H 5 0 ltac:(cbn;lia)) as [_ [_ [v [E Bits]]]].
  change (ev d st (tree 5 0) = value 224 v) in E.
  pose proof (PhysicalPc.get d st H _ _ _ _ (positions 32 ltac:(lia))) as [X F].
  pose proof (join_value d st 7 224 (op (tag_pin 32)) _ _ _ ltac:(lia) ltac:(lia) F E) as J.
  change (ev d st grouped = value 231 (parts (word st (id (tag_pin 32))) v 7 224)) in J.
  assert (C : 0<=parts (word st (id (tag_pin 32))) v 7 224<2^231).
  { unfold parts. apply HumaStoreChecker.bitwise_bounded with (bits_op:=orb);
       try exact Z.lor_spec;try reflexivity;try lia.
    - rewrite Z.shiftl_mul_pow2 by lia. pose proof (Z.mod_pos_bound (word st (id (tag_pin 32))) (2^7) ltac:(lia)). lia.
    - pose proof (Z.mod_pos_bound v (2^224) ltac:(lia)). lia. }
  assert (GB : good d st 231 (RV.lit 231 reset_map) reset_map) by (split;[unfold reset_map;lia|reflexivity]).
  pose proof (LoadLogic.mux d st H _ _ _ _ _ _ _ true _ reset_map circuit ltac:(lia) R
    (conj C J) GB) as [_ U].
  unfold rename,pick,bundle. cbn [offset key]. unfold word at 1.
  rewrite (WbBase.observed_pin _ _ _ _ _ U).
  assert (N : nth_error (map (word st) (blocks 5 0)) (Z.to_nat (31-r)) = Some (word st k)).
  { exact (List.map_nth_error _ _ _ A). }
  destruct (Bits _ _ N) as [B G].
  change (bitSlice (parts (word st (id (tag_pin 32))) v 7 224) (7*r) (7*r+7) = word st k).
  rewrite bitSlice_alt by lia. unfold bitSlice'. replace (7*r+7-7*r) with 7 by lia.
  apply Z.bits_inj. intro j. destruct (Z_lt_ge_dec j 7).
  - rewrite Z.mod_pow2_bits_low by lia. destruct (Z_lt_ge_dec j 0).
    + now rewrite !Z.testbit_neg_r by lia.
    + rewrite <- Z.shiftr_div_pow2, Z.shiftr_spec by lia. unfold parts.
      rewrite Z.lor_spec,Z.shiftl_spec_low,Z.mod_pow2_bits_low by lia.
      rewrite <- (G j ltac:(lia)). rewrite Z2Nat.id by lia. cbn [orb]. f_equal.
      change (7 * 2 ^ Z.of_nat 5) with 224. lia.
  - rewrite Z.mod_pow2_bits_high by lia. rewrite <- (Z.mod_small _ _ B) at 1.
    now rewrite Z.mod_pow2_bits_high by lia.
Qed.
End Run.
Lemma zero start env s j:
 DutTrace.legal start env s j -> rename (fst (s j)) 0=0.
Proof.
 induction j as [|j IH];intro L;
  destruct (MatchDecodeBus.reset _ _ _ _ L) as [d [H R]].
 - assert (Z:MatchDecodeBus.powered (env O)=false).
   { destruct L as (m&ins&outs&rows&M&D&O1&Q&S0&[_ T]&_).
     change (sfind 2 (env O)=value 1 0) in T. unfold MatchDecodeBus.powered,flag,word. now rewrite T. }
   rewrite Z in R. unfold rename,pick,bundle. cbn [offset key]. rewrite (StateNextTimeline.reset_bus _ _ H R). reflexivity.
 - destruct (MatchDecodeBus.powered _) eqn:P.
   2:{ unfold rename,pick,bundle. cbn [offset key]. rewrite (StateNextTimeline.reset_bus _ _ H R). reflexivity. }
   rewrite (extract d _ H 0 212208 R ltac:(lia) eq_refl).
   pose proof (SpecArch.inactive d _ H (fun i I=>SpecRetire.live _ _ _ _ _ L I)) as N.
   assert (D:drives (tag_pin 0) 7 (VExprCond (node 212190) (node 212207) (node 256534))) by (vm_compute;reflexivity).
   pose proof (LoadLogic.mux d _ H _ _ _ _ _ _ _ false _ _ D ltac:(lia) N
     (PhysicalPc.get d _ H 212207 7 356 318 ltac:(vm_compute;auto))
     (PhysicalPc.get d _ H 256534 7 863 452 ltac:(vm_compute;auto))) as T.
   destruct (DutEdge.at_edge _ _ _ _ L) as [e [A U]].
   assert (F:Capture.ff 7 (Tap 256534 7 None 863 452) (bundle 0)) by (vm_compute;repeat split;discriminate).
   exact (eq_trans (MatchFtqBus.same _ _ _ _ _ T)
      (eq_trans (Capture.capture _ _ _ A U _ _ _ F) (IH (DutEdge.previous _ _ _ _ L)))).
Qed.
End SpecFlush.
