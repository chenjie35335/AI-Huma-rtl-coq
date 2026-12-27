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
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect.
Import Frame NativeStore Pack Select.
From Huma Require Import HumaDutBus HumaDutSlots.
Import Bus.
From Huma Require Import HumaDutLoadCore HumaDutInput HumaDutEdge HumaDutCapture
  HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2 HumaDutSlotsBank3
  HumaDutSlotsBank4 HumaDutCapture2 HumaStore.
Import Capture.
From Huma Require Import HumaDutStq HumaDutStqLanes HumaDutStqPack HumaDutStqArray.
Import Stq StqPack StqArray.
From Huma Require Import HumaDutStqRead HumaDutStqPorts0 HumaDutStqPorts1.
From Huma Require Import HumaDutStqTrace HumaDutStqUpdate HumaDutStqWrite LatestVisibleWrite.
Import StqUpdate StqWrite StqTrace.
From Huma Require Import HumaDutStqDataPrf HumaDutStqDataSelect HumaDutReadZero
  HumaDutArb HumaDutArbGate HumaDutArbMerge HumaDutArbMarks HumaDutArbEnable.
Import ReadZero Arb StqDataSelect.
From Huma Require Import HumaDutStqDataPath HumaDutReadRoute.
Import StqDataPath ArbMarks.
From Huma Require Import HumaDutStqDataForward HumaDutStqDataMerge HumaDutStqDataLive.
Import StqDataMerge StqDataForward.
From Huma Require Import HumaDutCsrPathPrf HumaDutCsrPathBypass HumaDutCsrPathLate HumaDutCsrPathFast HumaDutCsrIrq HumaDutCsrWrite.
Import CsrPathBypass.
Module CsrPathForward.
Definition src := Tap 16304 165 (Some 151) 395 28.
Lemma reference : proper 7 src.
Proof. vm_compute;repeat constructor;discriminate. Qed.
Section Run.
Variables d st:State.
Hypothesis H:observed d st.
Lemma selected : CsrPathPrf.bypass st=(late st (CsrPathPrf.tag st) || fast st (CsrPathPrf.tag st)).
Proof.
 pose proof (ArbEnable.tree d st _ _ (CsrPathBypass.marks _ _ H _ _ _ reference delayed_ok checkedLate)
    ltac:(rewrite length_map;reflexivity)) as D.
 pose proof (tree27 d st _ _ (CsrPathBypass.marks _ _ H _ _ _ reference live_ok checkedFast)
    ltac:(rewrite length_map;reflexivity)) as L.
 assert (Fold : forall cs k, fold_right orb false (map (hit st k) cs) = existsb (hit st k) cs).
 { intros cs k. induction cs as [|c cs IH];[reflexivity|]. cbn [map fold_right existsb]. now rewrite IH. }
 rewrite Fold in D,L.
 pose proof (reduce d st H _ _ (Stq.Pin 45084 407 385) _ D ltac:(vm_compute;reflexivity)) as P.
 pose proof (reduce d st H _ _ (Stq.Pin 45085 505 501) _ L ltac:(vm_compute;reflexivity)) as Q.
 rewrite late_hit in P.
 change (LoadLogic.flag st 45084=late st (CsrPathPrf.tag st)) in P.
 change (LoadLogic.flag st 45085=fast st (CsrPathPrf.tag st)) in Q.
 rewrite <-P,<-Q.
 exact (ReadRoute.bit_value d st _ _ (CsrIrq.lor d st H 45086 508 487 45084 45085 _ _
   ltac:(vm_compute;reflexivity) (LoadLogic.tap_bit _ _ H 45084 407 385 ltac:(vm_compute;auto))
   (LoadLogic.tap_bit _ _ H 45085 505 501 ltac:(vm_compute;auto)))).
Qed.
Lemma value : word st 45087=StqDataForward.bypass st (CsrPathPrf.tag st).
Proof.
 pose proof (CsrPathBypass.sum _ _ H _ _ _ reference delayed_ok checkedLate ltac:(discriminate)) as X.
 pose proof (CsrPathBypass.sum _ _ H _ _ _ reference live_ok checkedFast ltac:(discriminate)) as Y.
 rewrite late_value in X. unfold StqDataForward.bypass. rewrite Z.lor_comm.
 exact (as_word d st (L 45087 644 152) _
    (ArbMerge.pair d st H (L 45087 644 152) _ _ _ _ ltac:(vm_compute;reflexivity) X Y)).
Qed.
End Run.
End CsrPathForward.
