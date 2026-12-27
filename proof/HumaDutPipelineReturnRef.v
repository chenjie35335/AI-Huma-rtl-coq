From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutBus HumaDutSlots
  HumaDutSlotsBank0 HumaDutPack HumaDutSelect HumaDutCapture HumaDutCapture0
  HumaDutPc HumaDutDest.
Import Frame NativeStore Bus Capture PhysicalPc.
From Huma Require Import HumaDutNpc HumaDutPriority HumaDutEdge HumaDutEdgeRetire.
Import Npc.
From Huma Require Import HumaDutCsrEvent HumaDutLoadCore.
From Huma Require Import HumaDutNpcFault HumaDutNpcEvent.
Import LoadLogic.
From Huma Require Import HumaDutLoadFetch HumaDutLoadDecode HumaDutLoadHistory
  HumaDutLdClass HumaDutNpcFetch HumaDutReadRoute.
From Huma Require Import HumaDutSeqDecode HumaDutFetchLine.

From Huma Require Import HumaDutSeqFetch HumaDutPclenShared HumaDutMatchSource
 HumaDutMatchFtqRead HumaDutMatchFtqOrigin HumaDutMatchFront HumaDutStq
 HumaDutNpcTrace HumaDutGprOrigin HumaDutGprOriginCert HumaDutGprCommit
 HumaDutGprSplit HumaDutGprTrace HumaDutNoWriteTrace HumaDutNoWrite HumaDutWb
 HumaDutGprAddr HumaDutGprData HumaDutRobFlags HumaDutRetire HumaDutCsrIrq
 HumaDutRobMask HumaDutReadTrace HumaDutStqProtocol HumaDutChecker HumaDutMatchReplay.

From Huma Require Import HumaDutSequential HumaDutGprPermit HumaDutGprOriginLink HumaDutGprOriginMatch.


From Huma Require Import HumaDutGrant HumaDutBankRead HumaDutCsrRead HumaDutLdEnable
 HumaDutModeNext HumaDutModeNextFlush HumaDutModeStep HumaDutTrapAgreement HumaDutTrapCases HumaDutCsrTrace HumaDutCsrRoute HumaDutCsrSlots0 HumaDutCsr HumaDutModePolicy HumaDutCsrNormalMasks HumaDutCsrNormalFinal HumaDutCsrNormalInject HumaDutModeEvent HumaDutCsrAlias HumaDutBankRef HumaDutCsrReadonly HumaDutCsrSlots1 HumaDutCsrCommands HumaDutTransactions HumaDutCsrNormalMisaLink HumaDutCsrNormalPins HumaDutCsrSlots2 HumaDutCsrSlots3 HumaDutCsrSlots4 HumaDutStoreRetirement HumaDutFenceNextEntry HumaDutFenceNextDenied HumaDutFence.
From Huma Require Import HumaDutFenceNextSlot HumaDutNormalBank HumaDutCsrPathExact HumaDutPipelineSeipPassive.
From Huma Require Import HumaDutPipelineFenceCsr HumaDutPipelineWidth HumaDutFenceNextControl
 HumaDutRobDoneGrant HumaDutRobDoneSpan HumaDutWbBase HumaDutSeip HumaDutStqFastTypeQNoA.
From Huma Require Import HumaDutPipelineFenceBank HumaDutPipelinePassiveBank
 HumaDutFenceNextFetch HumaDutCsrPathDenied.
From Huma Require Import HumaDutPipelineReturnHead HumaDutModeNextLegal HumaDutLdStep
 HumaDutCsrPrecise HumaDutCsrNormalStatus HumaDutCsrNormalDut HumaDutCsrNormalStep
 HumaDutStatusBits HumaDutStatusRef HumaDutTrapNextReplay HumaDutTrapLogic HumaDutModeDut.
Import Select Pack StatusBits PhysicalEvent CsrRoute.
Local Open Scope Z_scope.
Module PipelineReturnRef.
Definition mword x :=
 parts (StatusBits.field x 18 14)
  (parts (parts (parts (if StatusBits.field x 11 2=?3 then StatusBits.field x 17 1 else 0)
           (StatusBits.field x 13 4) 1 4) (parts 0 (StatusBits.field x 8 3) 2 3) 5 5)
    (parts (parts 1 (StatusBits.field x 4 3) 1 3)
          (parts (StatusBits.field x 7 1) (StatusBits.field x 0 3) 1 3) 4 4) 10 8) 14 18.
Definition sword x :=
 parts (StatusBits.field x 18 14)
  (parts (parts (parts 0 (StatusBits.field x 9 8) 1 8) (parts 0 (StatusBits.field x 6 2) 1 2) 9 3)
   (parts (parts 1 (StatusBits.field x 2 3) 1 3)
    (parts (StatusBits.field x 5 1) (StatusBits.field x 0 1) 1 1) 4 2) 12 6) 14 18.
Definition mexpr :=
 join 32 18 (StatusRef.s 18 14)
  (join 18 8 (join 10 5 (join 5 4 (node 73483) (StatusRef.s 13 4))
    (join 5 3 (RV.lit 2 0) (StatusRef.s 8 3)))
    (join 8 4 (join 4 3 (RV.lit 1 1) (StatusRef.s 4 3))
      (join 4 3 (StatusRef.s 7 1) (StatusRef.s 0 3)))).
Definition sexpr :=
 join 32 18 (StatusRef.s 18 14)
  (join 18 6 (join 12 3 (join 9 8 (node 66418) (StatusRef.s 9 8))
    (join 3 2 (node 66393) (StatusRef.s 6 2)))
   (join 6 2 (join 4 3 (node 66371) (StatusRef.s 2 3))
    (join 2 1 (node 66346) (StatusRef.s 0 1)))).
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Let x:=word st 232778.
Lemma piece i n:0<=i -> 0<n -> i+n<=32 ->
 good d st n (StatusRef.s i n) (StatusBits.field x i n).
Proof. apply (StatusBits.slice_good _ _ H _ _ _ 846 812 ltac:(vm_compute;auto)). Qed.
Lemma mpp:PhysicalGuard.read d st 73474 (negb (StatusBits.field x 11 2=?3)).
Proof.
 apply (compute d st H 73474 1 11 58
  (VExprBinOp VBinNEq (StatusRef.s 11 2) (RV.lit 2 3)) _ ltac:(vm_compute;reflexivity)).
 destruct (piece 11 2 ltac:(lia) ltac:(lia) ltac:(lia)) as [B G].
 unfold ev,RV.resize,RV.cast in *. cbn [evalExpr sfbits]. rewrite G.
 change (0<=StatusBits.field x 11 2<4) in B.
 remember (StatusBits.field x 11 2) as z. clear -B. assert (R:z=0 \/ z=1 \/ z=2 \/ z=3) by lia.
 destruct R as [->|[->|[->| ->]]];reflexivity.
Qed.
Lemma machine_bit : ev d st (node 73483) =
 value 1 (if StatusBits.field x 11 2=?3 then StatusBits.field x 17 1 else 0).
Proof.
 pose proof (LoadLogic.mux d st H 73483 42 267 1 73474 (RV.lit 1 0) (StatusRef.s 17 1)
   _ 0 _ ltac:(vm_compute;reflexivity) ltac:(lia) mpp ltac:(split;[lia|reflexivity])
    (piece 17 1 ltac:(lia) ltac:(lia) ltac:(lia))) as Y.
 destruct (_ =? _);exact (proj2 Y).
Qed.
Lemma low k i p n : flag st 73420=false ->
 row_at cells p n=Some (eqn k (VExprBinOp VBinBAnd (node 73420) (StatusRef.s i 1))) ->
 0<=i<32 -> ev d st (node k)=value 1 0.
Proof.
 intros Z R B. apply (compute d st H _ _ _ _ _ _ R).
 pose proof (tap_bit _ _ H 73420 94 948 ltac:(vm_compute;auto)) as S0. rewrite Z in S0.
 destruct (piece i 1 ltac:(lia) ltac:(lia) ltac:(lia)) as [Q X].
 unfold ev,RV.resize,RV.cast in *. cbn [evalExpr sfbits]. rewrite X.
 unfold node. cbn [evalExpr]. unfold PhysicalGuard.read in S0. now rewrite S0.
Qed.
Lemma sdata : flag st 73420=false -> good d st 32 sexpr (sword x).
Proof.
 intro Z.
 pose proof (tap_bit _ _ H 73420 94 948 ltac:(vm_compute;auto)) as S0. rewrite Z in S0.
 pose proof (low 66418 17 104 720 Z ltac:(vm_compute;reflexivity) ltac:(lia)) as A.
 pose proof (low 66393 8 104 719 Z ltac:(vm_compute;reflexivity) ltac:(lia)) as B.
 pose proof (proj2 (LoadLogic.mux d st H 66371 104 718 1 73420 (StatusRef.s 5 1) (RV.lit 1 1)
   _ _ 1 ltac:(vm_compute;reflexivity) ltac:(lia) S0 (piece 5 1 ltac:(lia) ltac:(lia) ltac:(lia))
   ltac:(split;[lia|reflexivity]))) as C.
 pose proof (proj2 (LoadLogic.mux d st H 66346 104 717 1 73420 (StatusRef.s 1 1) (StatusRef.s 5 1)
   _ _ _ ltac:(vm_compute;reflexivity) ltac:(lia) S0 (piece 1 1 ltac:(lia) ltac:(lia) ltac:(lia))
   (piece 5 1 ltac:(lia) ltac:(lia) ltac:(lia)))) as D.
 unfold sword,sexpr. split;[apply (StatusBits.bound _ _ 14 18);lia|].
 repeat match goal with
 | |- ev _ _ _ = value _ (parts _ _ ?w ?n) =>
      refine (join_value d st w n _ _ _ _ ltac:(lia) ltac:(lia) _ _)
 | |- ev _ _ (node _) = _ => assumption
 | |- ev _ _ _ = value _ (StatusBits.field _ ?i ?n) =>
      exact (proj2 (piece i n ltac:(lia) ltac:(lia) ltac:(lia)))
 end.
Qed.
Lemma mdata : good d st 32 mexpr (mword x).
Proof.
 unfold mword,mexpr. split;[apply (StatusBits.bound _ _ 14 18);lia|].
 repeat match goal with
 | |- ev _ _ _ = value _ (parts _ _ ?w ?n) =>
      refine (join_value d st w n _ _ _ _ ltac:(lia) ltac:(lia) _ _)
 | |- ev _ _ (node _) = _ => exact machine_bit
 | |- ev _ _ _ = value _ (StatusBits.field _ ?i ?n) =>
      exact (proj2 (piece i n ltac:(lia) ltac:(lia) ltac:(lia)))
 | |- _ => reflexivity
 end.
Qed.
Lemma as_word k z:good d st 32 (node k) z -> word st k=z.
Proof. intro Y. unfold word. now rewrite (WbBase.observed_pin _ _ _ _ _ (proj2 Y)). Qed.
Lemma restore (m:bool): ModeNextLegal.denied st m=false ->
 word st (if m then 74179 else 73386) = if m then mword x else sword x.
Proof.
 destruct m.
 - intro M. apply negb_false_iff in M. pose proof (tap_bit _ _ H 74209 11 65 ltac:(vm_compute;auto)) as V.
   rewrite M in V. exact (as_word _ _ (LoadLogic.mux d st H 74179 221 665 32 74209 mexpr (node 73439) _ _ _
     ltac:(vm_compute;reflexivity) ltac:(lia) V mdata (PhysicalPc.get _ _ H 73439 32 217 145 ltac:(vm_compute;auto)))).
 - intro S0. pose proof (tap_bit _ _ H 73420 94 948 ltac:(vm_compute;auto)) as V.
   change (flag st 73420=false) in S0. rewrite S0 in V. exact (as_word _ _ (LoadLogic.mux d st H 73386 108 100 32 73420 (node 232778) sexpr _ _ _
     ltac:(vm_compute;reflexivity) ltac:(lia) V (PhysicalPc.get _ _ H 232778 32 846 812 ltac:(vm_compute;auto)) (sdata S0))).
Qed.
End Circuit.
End PipelineReturnRef.
