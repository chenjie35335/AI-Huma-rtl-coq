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
Module NpcDeepJalIqClass.
Section Run.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation B:=(PhysicalGuard.read d st).
Lemma gate l x y c : 0<=l<8 -> active st l -> raw st l mod 128=111 -> 0<=c<128 ->
 drives x 1 (compare (pin (inst l)) c) -> drives y 1 (la (op (en (path l))) (op x)) ->
 B (id y) (111=?c).
Proof.
 intros L V J C X Y. destruct (taps _ L) as [E T].
 pose proof (LoadLogic.tap_bit d st H _ _ _ E) as P. unfold active in V. rewrite V in P.
 pose proof (good_tap d st H 7 (t (pin (inst l)) 32 0) ltac:(lia) ltac:(unfold proper;split;[exact T|cbn [t Bus.offset Bus.size];lia])) as K.
 change (good d st 7 (tap_expr 7 (t (pin (inst l)) 32 0)) (StqWrite.cut (raw st l) 0 7)) in K.
 rewrite StqWrite.cut_zero in K by lia. change (raw st l mod 2^7=111) in J. rewrite J in K.
 pose proof (NpcDeepIqBranch.equal d st H _ 7 _ _ 111 c X K ltac:(split;[exact C|reflexivity])) as N.
 exact (ReadZero.logical d st H _ _ _ true (111=?c) Y P N).
Qed.
Theorem jump l:0<=l<8 -> active st l -> raw st l mod 128=111 ->
 B (id (jj (path l))) true /\ B (id (jb (path l))) false /\ word st (key (cls l))=3.
Proof.
 intros L V J. destruct (proj1 (check _ L)) as (A&D&C&F&R&S&I&M&O).
 pose proof (gate _ _ _ 111 L V J ltac:(lia) A D) as U.
 pose proof (gate _ _ _ 99 L V J ltac:(lia) C F) as Y.
 pose proof (gate _ _ _ 103 L V J ltac:(lia) R S) as Z.
 split;[exact U|]. split;[exact Y|].
 pose proof (LoadLogic.mux _ _ H _ _ _ _ _ _ _ true 3 0 I ltac:(lia) U
    ltac:(split;[lia|reflexivity]) ltac:(split;[lia|reflexivity])) as G.
 pose proof (LoadLogic.mux _ _ H _ _ _ _ _ _ _ false 1 3 M ltac:(lia) Y
    ltac:(split;[lia|reflexivity]) G) as Q.
 exact (MatchFtqBus.same d st _ _ _ (LoadLogic.mux _ _ H _ _ _ _ _ _ _ false 2 3 O ltac:(lia) Z
    ltac:(split;[lia|reflexivity]) Q)).
Qed.
End Run.
End NpcDeepJalIqClass.
