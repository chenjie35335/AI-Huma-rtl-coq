From Coq Require Import btauto.Btauto.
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
From Huma Require Import HumaDutReadRoute HumaDutArbBus HumaDutReadTree.
From Huma Require Import HumaDutCapture HumaDutMatchFtqLogic.
From Huma Require Import HumaDutPtwNextLine.
Module PtwLineCheck.
Import PtwLine.
Definition capture_eq w (a t:Bus.tap):=
  row_at cells (Bus.page a) (Bus.index a) = Some (RV.Eqn (Bus.key a) w true None (RV.resize w (Capture.rhs w t))).
Definition checks n:=cell n /\
  capture_eq 1 (payload n 1 0) (din n 28) /\
  capture_eq 20 (payload n 20 2) (din n 8) /\
  capture_eq 8 (payload n 8 1) (din n 0).
Lemma source : located 400 36 330363 3840.
Proof. vm_compute;auto. Qed.
Lemma ports n : (n<64)%nat -> checks n -> cell n /\ flops n.
Proof.
  intros N [C [A [B D]]]. split;[exact C|]. unfold flops.
  assert (F:forall w o i,0<w -> 0<=o -> o+w<=60 ->
    capture_eq w (payload n w i) (din n o) -> Capture.ff w (payload n w i) (din n o)).
  { intros w o i W O Q E. split;[reflexivity|]. split;[assumption|]. split;[|exact E].
    split;[exact source|]. unfold Capture.len,Capture.shifted,din,pos. cbn [Bus.offset Bus.size]. change (3840=?4) with false. rewrite andb_false_r. lia. }
  split;[apply F;try lia;exact A|]. split;apply F;try lia;assumption.
Qed.
End PtwLineCheck.
