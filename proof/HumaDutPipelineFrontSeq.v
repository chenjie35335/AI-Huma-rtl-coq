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

From Huma Require Import HumaDutReadZero HumaDutPc HumaDutFetchLine.
Import Bus Pack Select ReadZero.
From Huma Require Import HumaDutDest HumaDutFtqPcIndex HumaDutReadBank HumaDutCapture HumaDutCapture0 HumaDutEdge HumaDutEdgeRetire.
Import FtqPcIndex.
From Huma Require Import HumaDutMatchFtq HumaDutMatchFtqLogic.
From Huma Require Import HumaDutWalkNextIqArray.
Import MatchFtqBus WalkIq.
From Huma Require Import HumaDutWalkNextIqMask HumaDutStqPack.
From Huma Require Import HumaDutWalkNextIqRead HumaDutArbBus HumaDutLoadCore HumaDutStqWrite HumaDutWalkNextIqFlat.
Import ArbBus LoadLogic.
From Huma Require Import HumaDutNpcDeepJalIqFields HumaDutNpcDeepFormats HumaDutNpcNextDirect HumaDutStatusBits HumaDutNpcNextField
 HumaDutArb HumaDutArbGate HumaDutNpcDeepIqBranch HumaDutNpc HumaDutCsrIrq HumaDutExMulMask.
Import ReadZero NpcDeepJalIqFields.
From Huma Require Import HumaDutNpcDeepJalIqPins HumaDutWbRobMask.
Import NpcDeepJalIqPins.
From Huma Require Import HumaDutNpcDeepJalIqCircuit.
Import NpcDeepJalIqCircuit.
From Huma Require Import HumaDutNpcDeepJalIqOffset HumaDutNpcDeepJalIqOrigin
 HumaDutNpcDeepJalIqTrace HumaDutNpcDeepJalIqGroup HumaDutMatchFront HumaDutWalkNextIqOrigin HumaDutWbRobRetained
 HumaDutNpcDeepJalPdControl HumaDutNpcDeepJalPdKind HumaDutNpcDeepJalPdVote HumaDutNpcDeepJalPdTarget HumaDutNpcDeepJalPdFirst
 HumaDutNpcDeepJalFifoBase HumaDutNpcDeepJalPath HumaDutNpcDeepJalFront HumaDutNpcDeepPickAssignment HumaDutRobDoneExecute
 HumaDutRobDoneEnqueue HumaDutGprOriginMatch HumaDutMatchExtract HumaDutMatchSource HumaDutStq HumaDutMatchDecodeBus.
Import MatchFront NpcDeepJalIqOrigin.
From Huma Require Import HumaDutNpcDeepJalIqClass HumaDutNpcDeepJalPdVector HumaDutReadRoute
 HumaDutNpcNextCond HumaDutRobDoneGrant HumaDutReclaim.
From Huma Require Import HumaDutNpcDeepJalFifoMux HumaDutNpcDeepJalFifoTrace HumaDutNpcDeepJalFifoBits HumaDutNpcDeepJalFifoEdge
 HumaDutPclenFifoRead HumaDutMatchHold HumaDutPclenFifoBus HumaDutPclenFifoData HumaDutFrontValidPins.


From Huma Require Import HumaDutNpcDeepJalIqTruncate HumaDutNpcDeepJalIqHeld HumaDutFrontPacket.
From Huma Require Import HumaDutNpcDeepJalIqStop HumaDutNpcDeepJalIqKeep HumaDutFrontStage HumaDutNpcDeepJalIqForward.

From Huma Require Import HumaDutNpcDeepJalIqFirst HumaDutNpcDeepJalIbRank
 HumaDutNpcDeepJalWriteHistory HumaDutNpcDeepJalWriteBus HumaDutPclenRead.
From Huma Require Import HumaDutPipelineFrontDirection HumaDutPipelineFrontPrefix HumaDutPipelineFrontContiguous HumaDutNpcDeepJalIqAbsent HumaDutWalkNextIqLine HumaDutWalkNextBareGroup HumaDutReadTree HumaDutRobFlags.

From Huma Require Import HumaDutPipelineFrontSeqCounter HumaDutPipelineFrontSeqControl
 HumaDutPipelineFrontSeqAddress HumaDutFrontRetirePc HumaDutMatchFtqRead HumaDutContNextGate HumaDutMatchDiagJoint.
Module PipelineFrontSeq.
Import PipelineFrontSeqControl NpcDeepJalPdVector.
Lemma corrected d st : observed d st ->
 (forall i,0<=i<8 -> NpcDeepJalPdKind.taken st i=false) ->
 word st 277363=StqWrite.cut (word st 160399) 544 32.
Proof.
 intros H T. pose proof (ArbBus.evaluate _ _ _ H (checked true)) as E.
 change (good d st 8 (expr (pack8 true)) (bits st true)) in E.
 destruct E as [B E].
 assert (R:bits st true=0).
 { apply Z.bits_inj. intro i. rewrite Z.bits_0.
   destruct (Z_lt_ge_dec i 0);[now apply Z.testbit_neg_r|].
   destruct (Z_lt_ge_dec i 8).
   - rewrite (at_bit _ _ true i H ltac:(lia)). exact (T i ltac:(lia)).
   - destruct (Z.eq_dec (bits st true) 0) as [->|N];[apply Z.bits_0|].
     apply Z.bits_above_log2;[lia|]. assert (Z.log2 (bits st true)<8) by (apply Z.log2_lt_pow2;lia). lia. }
 rewrite R in E.
 assert (K:PhysicalGuard.read d st 172988 false).
 { apply (compute d st H 172988 1 323 650 (VExprUniOp VUniOr (expr (pack8 true))) _ ltac:(vm_compute;reflexivity)).
   unfold ev,RV.resize,RV.cast. cbn [evalExpr]. unfold ev in E. rewrite E. reflexivity. }
 exact (same d st _ _ _ (LoadLogic.mux d st H 277363 359 174 32 172988 (node 277362)
     (tap_expr 32 (Tap 160399 617 (Some 544) 105 690)) _ _ _ ltac:(vm_compute;reflexivity)
      ltac:(lia) K (PhysicalPc.get _ _ H 277362 32 358 411 ltac:(vm_compute;auto))
      (good_tap d st H 32 (Tap 160399 617 (Some 544) 105 690) ltac:(lia) ltac:(vm_compute;repeat constructor;discriminate)))).
Qed.
Lemma count d st x : observed d st -> (x<8)%nat ->
 (forall i,0<=i<8 -> (live st i <-> i<=Z.of_nat x)) ->
 rd d st 160390=value 7 (4*(Z.of_nat x+1)).
Proof.
 intros H X T.
 assert (F:forall i,(i<8)%nat -> rd d st (WalkGroup.lane i)=value 1 (Z.b2z (Nat.leb i x))).
 { intros i I. destruct (WalkGroup.checks _ I) as (_ & J & p & n & Y).
   pose proof (CsrIrq.land _ _ H _ _ _ _ _ _ _ J
    (tap_bit _ _ H 159120 482 383 ltac:(vm_compute;auto)) (tap_bit _ _ H _ _ _ Y)) as G.
   specialize (T (Z.of_nat i) ltac:(lia)). unfold live in T.
   rewrite (PipelineFrontPrefix.bit_value _ _ H (Z.of_nat i) ltac:(lia)),Nat2Z.id in T.
   assert (B:(flag st 159120 && flag st (WalkGroup.other i))=Nat.leb i x).
   { destruct (_ && _) eqn:B0;destruct (Nat.leb i x) eqn:E;try reflexivity.
     - apply Nat.leb_gt in E. pose proof (proj1 T eq_refl). lia.
     - apply Nat.leb_le in E. pose proof (proj2 T ltac:(lia)). discriminate. }
   rewrite <-B. exact G. }
 exact (PipelineFrontSeqCounter.r390 d st H x X (F 0%nat ltac:(lia)) (F 1%nat ltac:(lia)) (F 2%nat ltac:(lia)) (F 3%nat ltac:(lia)) (F 4%nat ltac:(lia)) (F 5%nat ltac:(lia)) (F 6%nat ltac:(lia)) (F 7%nat ltac:(lia))).
Qed.
Lemma line d st x : observed d st -> (x<8)%nat -> live st (Z.of_nat x) ->
 word st 160128 mod 64+4*Z.of_nat x<64.
Proof.
 intros H X T. unfold live in T.
 rewrite (PipelineFrontPrefix.bit_value _ _ H (Z.of_nat x) ltac:(lia)),Nat2Z.id in T.
 destruct (flag st 159120) eqn:G;[|discriminate].
 destruct (flag st (WalkGroup.other x)) eqn:R;[|discriminate].
 pose proof (WalkLine.in_line _ _ H _ X R) as S.
 change (bitSlice (word st 159121) 2 6 + Z.of_nat x <16) in S.
 rewrite bitSlice_alt in S by lia. unfold bitSlice' in S.
 change (word st 159121/4 mod 16 + Z.of_nat x <16) in S.
 pose proof (tap_bit _ _ H 159120 482 383 ltac:(vm_compute;auto)) as A. rewrite G in A.
 assert (V:word st 160128=word st 159121).
 { exact (MatchFtqBus.same _ _ _ _ _ (mux d st H 160128 483 720 32 159120
      (node 159121) (RV.lit 32 0) true (word st 159121) 0 ltac:(vm_compute;reflexivity)
      ltac:(lia) A (PhysicalPc.get d st H 159121 32 464 812 ltac:(vm_compute;auto)) ltac:(split;[lia|reflexivity]))). }
 rewrite V. set (a:=word st 159121) in *.
 pose proof (Z.div_mod a 4 ltac:(lia)). pose proof (Z.mod_pos_bound a 4 ltac:(lia)).
 pose proof (Z.div_mod (a/4) 16 ltac:(lia)). pose proof (Z.mod_pos_bound (a/4) 16 ltac:(lia)).
 assert (K:a mod 64=a mod 4+4*(a/4 mod 16)) by (symmetry;apply Z.mod_unique with (q:=a/4/16);lia).
 lia.
Qed.

Lemma seq d st : observed d st ->
 StqWrite.cut (NpcDeepJalIqGroup.source st) 544 32=word st 160393.
Proof.
 intro H. exact (ArbBus.slice d st _ 544 32 (Some (Tap 160393 32 None 517 159)) H NpcDeepJalIqGroup.group_valid
    ltac:(lia) ltac:(lia) ltac:(change (544+32<=617);lia) ltac:(vm_compute;reflexivity)).
Qed.
Lemma pc a l:0<=l<8 -> a mod 64+4*l<64 ->
 let c:=(a+l*4) mod 2^32 in
 (a mod 64+4*(l+1)<=?64)=(c mod 64<=?60) /\
 (a+4*(l+1)) mod 2^32=(c+4) mod 2^32.
Proof.
 intros L B c. split.
 - assert (K:c mod 64=a mod 64+4*l).
   { pose proof (Z.div_mod a 64 ltac:(lia)). pose proof (Z.mod_pos_bound a 64 ltac:(lia)).
     pose proof (Z.div_mod (a+l*4) (2^32) ltac:(lia)) as M. fold c in M.
     symmetry. apply Z.mod_unique with (q:=a/64-67108864*((a+l*4)/2^32));lia. }
   rewrite K. apply Bool.eq_true_iff_eq. rewrite !Z.leb_le. lia.
 - unfold c. rewrite Z.add_mod_idemp_l by lia. f_equal. lia.
Qed.
Theorem last init env s j i h k t p x :
 DutTrace.legal init env s j -> (i<8)%nat ->
 FrontPacket.path env s j (MatchFtqRead.ftq (cycle s j) i) h k t p ->
 MatchFtqRead.lane (cycle s j) i=Z.of_nat x -> (x<8)%nat ->
 NpcDeepJalIbRank.on (cycle s h) x=true ->
 ((x<7)%nat -> NpcDeepJalIbRank.on (cycle s h) (S x)=false) ->
 NpcDeepJalWriteHistory.taken (cycle s h) (Z.of_nat x)=false ->
 word (cycle s k) 277363=(if ContGate.cur (cycle s j) i mod 64 <=? 60
   then (ContGate.cur (cycle s j) i+4) mod 2^32
   else ((ContGate.cur (cycle s j) i+4) mod 2^32 /64)*64).
Proof.
 intros L I P X B V N D.
 destruct (packet _ _ _ _ _ _ _ _ _ _ L P B V N D) as [U T].
 pose proof (FrontRetirePc.address _ _ _ _ _ _ _ _ _ L I P) as C.
 destruct P as (J&K&_&_&_&_&O&_).
 pose proof (WbRobRetained.prefix _ _ _ _ k L ltac:(lia)) as Pk.
 destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ t L ltac:(lia))) as [dt Ht].
 destruct (Frame.at_edge _ _ _ _ Pk) as [dk Hk].
 change (MatchDiagJoint.pc_for (WalkGroup.source (cycle s t)) (MatchFtqRead.lane (cycle s j) i)=ContGate.cur (cycle s j) i) in C.
 rewrite X in C.
 change ((StqWrite.cut (WalkGroup.source (cycle s t)) 415 32+Z.of_nat x*4) mod 2^32=ContGate.cur (cycle s j) i) in C.
 rewrite (proj1 (WalkGroup.fields dt (cycle s t) Ht)) in C.
 pose proof (line dt (cycle s t) x Ht B (proj2 (U (Z.of_nat x) ltac:(lia)) ltac:(lia))) as R.
 destruct (pc _ (Z.of_nat x) ltac:(lia) R) as [A E].
 rewrite (corrected dk (cycle s k) Hk T).
 pose proof (NpcDeepJalIqTrace.recovered _ _ _ _ _ 544 32 Pk O ltac:(lia) ltac:(lia) ltac:(lia)) as Y.
 change (StqWrite.cut (word (cycle s k) 160399) 544 32=StqWrite.cut (NpcDeepJalIqGroup.source (cycle s t)) 544 32) in Y. rewrite Y.
 rewrite (seq dt (cycle s t) Ht), (PipelineFrontSeqAddress.result dt (cycle s t) Ht (4*(Z.of_nat x+1)) ltac:(lia) (count dt (cycle s t) x Ht B U)).
 now rewrite A,E,C.
Qed.
End PipelineFrontSeq.
