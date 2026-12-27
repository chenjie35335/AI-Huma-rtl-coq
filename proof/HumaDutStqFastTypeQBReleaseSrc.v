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
From Huma Require Import HumaDutMatchTree HumaDutMatchExtract HumaDutMatchPipe HumaDutMatchRename HumaDutMatchDecode
  HumaDutMatchFtqLogic HumaDutLoadCore HumaDutMatchLatch HumaDutMatchDispatch HumaDutStqWrite.
Import MatchTree MatchExtract MatchPipe LoadLogic.
From Huma Require Import HumaDutMatchDecodeBus HumaDutMatchReplay.
Import MatchDecodeBus MatchReplay.
From Huma Require Import HumaDutMatchPipeEdge HumaDutStq HumaDutExLoadBits HumaDutStqFastTypeQBMatrix HumaDutStqFastTypeQBClear HumaDutStqFastTypeQBDispatch.
From Huma Require Import HumaDutStqFastTypeQBStage .
From Huma Require Import HumaDutStqFastTypeQBTransfer .
From Huma Require Import HumaDutStqFastTypeQBStageBits .
From Huma Require Import HumaDutStqFastTypeQBEdge HumaDutStqFastTypeQBTrace.
From Huma Require Import HumaDutStqFastTypeQBTime .
From Huma Require Import HumaDutStqFastTypeQBPrefix HumaDutReadRoute.
From Huma Require Import HumaDutStqFastTypeQBPack .
From Huma Require Import HumaDutStqFastTypeQBNow .
From Huma Require Import HumaDutStqFastTypeQBNowEdge HumaDutReclaim HumaDutStqFastTypeQBOrigin.
From Huma Require Import HumaDutStqFastTypeQBFire .
From Huma Require Import HumaDutStqFastTypeQBUnion HumaDutWbRobMask HumaDutStqFastTypeQIdCert.
From Huma Require Import HumaDutStqFastTypeQBGrantTree HumaDutNpcDeepTagRelay HumaDutNpcDeepRelay HumaDutStqFastTypeQBClear HumaDutCapture HumaDutStqFastTypeQCutTag.
From Huma Require Import HumaDutStqFastTypeQBReleasePins HumaDutRobDoneExecute HumaDutRobDoneHead HumaDutRobDoneCursor HumaDutRobDoneCapacity HumaDutCsrIrq HumaDutReadRoute HumaDutRetire HumaDutStqFastTypeQBKeep.
Module StqFastTypeQBReleaseSrc.
Import ExLoadBits StqFastTypeQBPack StqFastTypeQBFire StqFastTypeQBReleasePins RobExecute.
Lemma witness start env s j k : DutTrace.legal start env s (S j) -> 0<=k<32 ->
 StqFastTypeQBClear.cleared (fst (s (S j))) k=true ->
 DutTrace.signal (env j) reset_n_id 1 1 /\
 exists l,flag (fst (s j)) (done l)=true /\ NpcDeepTagRelay.label (fst (s j)) l=k.
Proof.
 intros L K C. destruct (DutEdge.at_edge _ _ _ _ L) as [d [H U]].
 pose proof (Capture.capture _ _ _ H U _ _ _ ltac:(exact (ltac:(vm_compute;repeat constructor;discriminate):
  Capture.ff 32 (Tap 236992 32 None 849 1020) (Tap 330701 32 None 315 294)))) as Y.
 set (st:=fst (s j)).
 change (word (fst (s (S j))) 236992=word st 330701) in Y.
 pose proof (DutEdge.previous _ _ _ _ L) as J. destruct (reset _ _ _ _ J) as [f [B R]]. fold st in B,R.
 unfold StqFastTypeQBClear.cleared in C. rewrite Y,(MatchDecodeBus.mask f st 330701 315 294 32 (node 158912) _ _ B R
   ltac:(vm_compute;reflexivity) ltac:(lia) (PhysicalPc.get _ _ B 158912 32 309 7 ltac:(vm_compute;auto))) in C.
 destruct (RobCapacity.reset_value _ _ _ _ J) as [b P]. destruct b.
 2:{ assert (V:powered (env j)=false) by (destruct P as [_ E];change (sfind 2 (env j)=value 1 0) in E;
     unfold powered,flag,word;rewrite E;reflexivity). rewrite V,Z.bits_0 in C;discriminate. }
 rewrite (StqFastTypeQBKeep.power _ P) in C. split;[exact P|].
 pose proof (relay f st (ReadZero.L 53548 306 218) 32 (either (node 53546) (node 53547)) _
   B ltac:(lia) ltac:(vm_compute;reflexivity) (disjunction _ _ _ _ _ _ _ (gate B false) (gate B true))) as V.
 pose proof (drive f st B (ReadZero.L 158912 309 7) 32 (both (node 53548) (dup32 (node 158911))) _
   ltac:(lia) ltac:(vm_compute;reflexivity)
   (conjunction _ _ _ _ _ _ _ V (fill32 (node 158911) (flag st 158911) (RobHead.bg f st _ _ (tap_bit f st B 158911 288 206 ltac:(vm_compute;auto))))) k K) as E.
 change (Z.testbit (word st 158912) k=(finished st false k || finished st true k) && flag st 158911) in E.
 rewrite E,andb_true_iff,orb_true_iff in C. destruct C as [[X|X] _];[exists false|exists true];
 unfold finished in X;rewrite andb_true_iff,Z.eqb_eq in X;exact X.
Qed.
Section Slot.
Context (d st:State) (H:observed d st).
Lemma dispatched l : flag st (done l)=true -> flag st (slot l)=true.
Proof.
  destruct l.
  - pose proof (CsrIrq.land d st H 53163 295 58 236673 53168 _ _ ltac:(vm_compute;reflexivity)
      (tap_bit d st H 236673 849 701 ltac:(vm_compute;auto))
      (tap_bit d st H 53168 288 67 ltac:(vm_compute;auto))) as A.
    pose proof (CsrIrq.land d st H 53166 296 114 53163 53165 _ _ ltac:(vm_compute;reflexivity)
      A (tap_bit d st H 53165 110 396 ltac:(vm_compute;auto))) as C.
    change (flag st 53166=true -> flag st 236673=true).
    rewrite (ReadRoute.bit_value _ _ _ _ C),!andb_true_iff. tauto.
  - pose proof (CsrIrq.land d st H 53141 295 57 236644 53168 _ _ ltac:(vm_compute;reflexivity)
      (tap_bit d st H 236644 849 672 ltac:(vm_compute;auto))
      (tap_bit d st H 53168 288 67 ltac:(vm_compute;auto))) as A.
    pose proof (CsrIrq.land d st H 53144 296 113 53141 53143 _ _ ltac:(vm_compute;reflexivity)
      A (tap_bit d st H 53143 110 395 ltac:(vm_compute;auto))) as C.
    change (flag st 53144=true -> flag st 236644=true).
    rewrite (ReadRoute.bit_value _ _ _ _ C),!andb_true_iff. tauto.
Qed.
End Slot.
Theorem recent start env snapshots j l :
  DutTrace.legal start env snapshots (S j) ->
  flag (fst (snapshots (S j))) (done l)=true ->
  DutTrace.signal (env j) reset_n_id 1 1 /\ flag (fst (snapshots j)) (issued l)=true.
Proof.
  intros L C.
  destruct (Frame.at_edge _ _ _ _ L) as [d H].
  pose proof (dispatched _ _ H l C) as T.
  destruct (DutEdge.at_edge _ _ _ _ L) as [f [F U]].
  pose proof (DutEdge.previous _ _ _ _ L) as K.
  destruct (DutInput.at_edge _ _ _ _ K) as [g [G [A D]]].
  destruct (RobCapacity.reset_value _ _ _ _ K) as [b R].
  assert (X:PhysicalGuard.read g (fst (snapshots j)) 2 b)
    by exact (eq_trans (A _ _ _ Retire.reset_row) (proj2 R)).
  assert (V:word (fst (snapshots (S j))) (slot l) =
      if b then Z.b2z (flag (fst (snapshots j)) (issued l)) else 0).
  { destruct l.
    - unfold slot,issued. rewrite (RobCursor.capture _ _ _ 236673 1 329032 849 701 514 201 F U
        ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia)).
      pose proof (RobHead.g _ _ G 329032 514 201 1 (node 53179) 0 b (Z.b2z (flag (fst (snapshots j)) 53176))
        ltac:(vm_compute;reflexivity) ltac:(lia) X ltac:(lia) ltac:(destruct (flag (fst (snapshots j)) 53176);cbn;lia)
        (valid1 _ _ G)) as W.
      unfold word at 1. rewrite (WbBase.observed_pin _ _ _ _ _ W). reflexivity.
    - unfold slot,issued. rewrite (RobCursor.capture _ _ _ 236644 1 329236 849 672 514 167 F U
        ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia)).
      pose proof (RobHead.g _ _ G 329236 514 167 1 (node 53157) 0 b (Z.b2z (flag (fst (snapshots j)) 53154))
        ltac:(vm_compute;reflexivity) ltac:(lia) X ltac:(lia) ltac:(destruct (flag (fst (snapshots j)) 53154);cbn;lia)
        (valid0 _ _ G)) as W.
      unfold word at 1. rewrite (WbBase.observed_pin _ _ _ _ _ W). reflexivity. }
  unfold flag in T. rewrite V in T. destruct b;[|discriminate]. split; [exact R|].
  destruct (flag (fst (snapshots j)) (issued l));[reflexivity|discriminate].
Qed.
End StqFastTypeQBReleaseSrc.
