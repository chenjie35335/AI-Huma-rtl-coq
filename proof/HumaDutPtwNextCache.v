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
From Huma Require Import HumaDutLoadCore HumaDutInput HumaDutStq HumaDutRobFlags
  HumaDutReclaim HumaDutReadRoute.
From Huma Require Import HumaDutPtwNext HumaDutEdge HumaDutEdgeRetire HumaDutReadZero
  HumaDutPc HumaDutRetire.
From Huma Require HumaWalkChecker.
Import ReadZero LoadLogic PtwNext.
From Huma Require Import HumaDutPtwNextEdge.
Import PtwEdge.
From Huma Require Import HumaDutPtwNextLevel HumaDutPtwNextReg.
From Huma Require Import HumaDutPtwNextVpn.
From Huma Require Import HumaDutPtwNextAddress.
Import PtwAddress.
From Huma Require Import HumaDutPtwNextHit.
Import PtwHit.
From Huma Require Import HumaDutPtwNextState.
Import PtwState.
From Huma Require Import HumaDutPtwNextFsm HumaDutPtwNextRoute.
Import PtwFsm PtwRoute PtwVpn.
From Huma Require Import HumaDutPtwNextPacket.
Import PtwPacket.
From Huma Require Import HumaDutPtwNextClient.
Import PtwClient.
From Huma Require Import HumaDutPtwNextSave HumaDutReadTree.
Import PtwSave.
From Huma Require Import HumaDutPtwNextPublish HumaDutPtwNextHistory HumaDutPtwNextPair.
Import PtwPublish PtwHistory PtwPair.
From Huma Require Import HumaDutPtwNextResponse.
Import PtwResponse.
From Huma Require Import HumaDutPtwNextValid HumaDutPtwNextKeep HumaDutPtwNextAligned.
Module PtwCache.
Record slot := Slot { idx:Z; out:link; hid:link; pick_q:link; ff:link; fill:link; unused_q:link }.
Definition mask q := Tap 159859 64 (Some (idx q)) 156 360.
Definition head xs :=
  match xs with [] => RV.lit 130 0 | q::_ => op (out q) end.
Definition stage q xs :=
  enabled (out q) (node 177151) (hid q) (fill q) /\
  hidden (hid q) (node 177152) (unused_q q) (pick_q q) /\
  drives (pick_q q) 130 (VExprCond (tap_expr 1 (mask q)) (op (ff q)) (head xs)) /\
  atwidth (ff q) 130 /\ proper 1 (mask q).
Fixpoint ok xs :=
  match xs with [] => True | q::t => stage q t /\ ok t end.
Fixpoint selected st xs :=
  match xs with [] => None | q::t => if pick st 1 (mask q) =? 1 then Some q else selected st t end.
Definition read st q := word st (id (ff q)).
Definition selected_word st (s:option slot) := match s with None=>0 | Some q=>read st q end.
Section Logic.
Variables d st:State.
Hypotheses (H:observed d st) (U:routed d st).
Local Notation B := (PhysicalGuard.read d st).
Local Notation G := (good d st 130).
Lemma select q xs v : stage q xs -> G (head xs) v ->
  G (op (pick_q q)) (if pick st 1 (mask q) =? 1 then read st q else v).
Proof.
  intros (_ & _ & T & F & P) [W V].
  destruct (PhysicalPc.get _ _ H _ _ _ _ F) as [A D]. fold (read st q) in A,D.
  pose proof (RobFlags.bit_at _ _ H _ P) as C.
  assert (M:0<=(if pick st 1 (mask q) =? 1 then read st q else v)<2^130)
    by (destruct (_ =? _);assumption).
  split;[exact M|]. apply (compute _ _ H _ _ _ _ _ _ T).
  apply Pack.resize_same; [lia|exact M|]. unfold ev. cbn [evalExpr]. fold (ev d st).
  rewrite C,V. unfold ev,op,node. cbn [evalExpr]. unfold rd in D. rewrite D.
  destruct (_ =? _);reflexivity.
Qed.
Lemma chain xs : B 177151 true -> B 177152 false ->
  ok xs -> G (head xs) (selected_word st (selected st xs)).
Proof.
  intros X Y. induction xs as [|q t IH].
  - intro. split;[cbn;lia|reflexivity].
  - intros [S0 Rest]. pose proof (select q t _ S0 (IH Rest)) as R.
    destruct S0 as [A [C _]].
    pose proof (PtwSave.enable _ _ H U _ _ _ _ _ A X
      (PtwSave.off _ _ H U _ _ _ _ _ C Y R)) as E.
    cbn [selected]. destruct (pick st 1 (mask q) =? 1);exact E.
Qed.
Lemma lookup xs : flag st 177151=true -> flag st 177152=false ->
  head xs=node 329300 -> ok xs -> word st 329497=selected_word st (selected st xs).
Proof.
  intros A C D T. pose proof (tap_bit _ _ H 177151 360 599 ltac:(vm_compute;auto)) as X.
  pose proof (tap_bit _ _ H 177152 393 171 ltac:(vm_compute;auto)) as Y. rewrite A in X. rewrite C in Y.
  pose proof (chain xs X Y T) as Q. rewrite D in Q.
  destruct (LoadLogic.mux d st H 329495 803 630 130 177152 (node 232810) (node 329300) false _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) Y
    (PhysicalPc.get _ _ H 232810 130 846 844 ltac:(vm_compute;auto)) Q) as [W K].
  pose proof (mux_value _ _ H 329496 130 803 740 (node 177151) 329495 381441 _
    ltac:(vm_compute;reflexivity) ltac:(lia) W X K
    (U 381441 8%nat 845%nat ltac:(vm_compute;reflexivity))) as M.
  destruct (LoadLogic.mux d st H 329497 804 94 130 177151 (node 329496) (RV.lit 130 0) true _ 0
    ltac:(vm_compute;reflexivity) ltac:(lia) X (conj W M) ltac:(split;[lia|reflexivity])) as [_ V].
  change (rd d st 329497 = value 130 (selected_word st (selected st xs))) in V.
  rewrite (proj1 (typed _ _ H 804 94 329497 130 ltac:(vm_compute;auto))) in V.
  unfold word at 1. rewrite V. reflexivity.
Qed.
End Logic.
End PtwCache.
