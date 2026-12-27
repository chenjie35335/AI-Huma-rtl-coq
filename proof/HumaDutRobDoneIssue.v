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
From Huma Require Import HumaDutLoadCore HumaDutLoadDecode.
From Huma Require Import HumaDutLoadAddress.
Import LoadLogic.
From Huma Require Import HumaDutResult HumaDutDest HumaDutCsrIrq HumaDutReadRoute.
Import Result.
From Huma Require Import HumaDutReclaim HumaDutEdgeRetire.
From Huma Require Import HumaDutRobFlags HumaDutPriority HumaDutIrqWindow HumaDutEdge
 HumaDutRobDoneBase.
Import Done.
From Huma Require Import HumaDutRobDoneExecute HumaDutRobDoneIssueData HumaDutCapture
 HumaDutArbBus HumaDutInput HumaDutRetire.
Module RobIssue.
Import ArbBus RobExecute RobIssueData.
Definition incoming (l:bool) := Tap (packet l) 257 (Some 0) 651 (if l then 546 else 545).
Definition corrected (l:bool) := Cat
  (Wire 199 (Tap (packet l) 257 (Some 58) 651 (if l then 546 else 545)))
  (Cat (Wire 32 (Tap (if l then 53182 else 53159) 32 None 743 (if l then 680 else 679)))
    (Wire 26 (incoming l))).
Definition feedback (l:bool) := if l then 236665 else 236636.
Definition address (l:bool) := if l then 329031 else 329235.
Definition pin l := Tap (feedback l) 7 None 849 (if l then 693 else 664).
Definition input_tap l := Tap (address l) 257 (Some 19) 744 (if l then 760 else 759).
Lemma eqn_ff l : Capture.ff 7 (pin l) (input_tap l).
Proof. destruct l;vm_compute;repeat constructor;discriminate. Qed.
Lemma eqn_addr l : from_output (address l) 744 (if l then 760 else 759) (corrected l).
Proof. destruct l;vm_compute;reflexivity. Qed.
Lemma good_packet l : valid (corrected l).
Proof. destruct l;vm_compute;repeat constructor;discriminate. Qed.
Theorem provenance start env snapshots j l :
  DutTrace.legal start env snapshots (S j) ->
  let st:=fst (snapshots j) in let next:=fst (snapshots (S j)) in
  candidate next l=true ->
  DutTrace.signal (env j) reset_n_id 1 1 /\ flag st (issued l)=true /\
  word next (feedback l)=RobIssueData.source st l.
Proof.
  intros L st next C.
  destruct (recent _ _ _ _ _ L C) as [R I]. split;[exact R|]. split;[exact I|].
  destruct (DutEdge.at_edge _ _ _ _ L) as [d [H U]].
  destruct (DutInput.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [g [G [A D]]].
  pose proof (Capture.capture d st next H U _ _ _ (eqn_ff l)) as Q.
  change (word next (feedback l) = bitSlice (word st (address l)) 19 26) in Q.
  pose proof (driven g st _ _ _ _ true G (eq_trans (A _ _ _ Retire.reset_row) (proj2 R))
    (good_packet l) ltac:(destruct l;vm_compute;reflexivity) (eqn_addr l)) as X.
  rewrite Q,X, <- (issued_tag d st l H I), <- (nested (val st (corrected l))).
  pose proof (slice d st (corrected l) 0 26 (Some (incoming l)) H (good_packet l)
    ltac:(lia) ltac:(lia) ltac:(destruct l;vm_compute;discriminate)
    ltac:(destruct l;reflexivity)) as E.
  change (bitSlice (val st (corrected l)) 0 26 = bitSlice (word st (packet l)) 0 26) in E.
  rewrite E. apply nested.
Qed.
End RobIssue.
