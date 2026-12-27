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
From Huma Require Import HumaDutLoadCore HumaDutLoadAddress HumaDutStqWrite.
Import LoadLogic.
Module MatchTree.
Inductive tree :=
| Field (w:Z) (src:tap)
| Zero (w:Z)
| Cat (lhs rhs:tree).
Fixpoint width_of_tree tr :=
  match tr with
  | Field w _ | Zero w => w
  | Cat a b => width_of_tree a + width_of_tree b
  end.
Fixpoint well tr :=
  match tr with
  | Field w t => 0 < w /\ proper w t
  | Zero w => 0 < w
  | Cat a b => well a /\ well b /\ width_of_tree b < 2^32
  end.
Fixpoint expr tr :=
  match tr with
  | Field w t => tap_expr w t
  | Zero w => RV.lit w 0
  | Cat a b => join (width_of_tree tr) (width_of_tree b) (expr a) (expr b)
  end.
Fixpoint contents st tr :=
  match tr with
  | Field w t => pick st w t
  | Zero w => 0
  | Cat a b => parts (contents st a) (contents st b) (width_of_tree a) (width_of_tree b)
  end.
Lemma positive tr : well tr -> 0 < width_of_tree tr.
Proof.
  induction tr;cbn;[tauto|tauto|].
  intros [A [B _]]. specialize (IHtr1 A). specialize (IHtr2 B). lia.
Qed.
Lemma evaluate d st tr :
  observed d st -> well tr -> good d st (width_of_tree tr) (expr tr) (contents st tr).
Proof.
  intro H. induction tr;cbn [width_of_tree well expr contents].
  - intros [W T]. now apply good_tap.
  - intro W. split; [split;[lia|apply Z.pow_pos_nonneg;lia]|reflexivity].
  - intros [X [Y U]]. apply LoadAddress.combine;
      [exact (positive _ X)|split; [exact (positive _ Y)|exact U]|now apply IHtr1|now apply IHtr2].
Qed.
End MatchTree.
