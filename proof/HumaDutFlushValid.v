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
From Huma Require Import HumaDutBus HumaDutSlots HumaDutRetire HumaDutSlotsBank1
  HumaDutCapture HumaDutCapture1 HumaDutInput HumaDutWb HumaDutEdge.
Import Bus Capture.
From Huma Require Import HumaDutDest HumaDutSlotsBank3 HumaDutSlotsBank4
  HumaDutCapture3 HumaDutEdgeRetire HumaDutCsrIrq HumaDutLoadCore.
From Huma Require Import HumaDutPc HumaDutLdEnable HumaDutLdTrace
  HumaDutSlotsBank2 HumaDutCapture2 HumaDutStqTrace HumaDutStqProtocol
  HumaDutStqCommit HumaStore HumaDutReadRoute.
Import LoadLogic.
From Huma Require Import HumaDutWalkPorts HumaDutNpcRob.
Module FlushValid.
Theorem on_trace start env snapshots j :
  DutTrace.legal start env snapshots j ->
  DutTrace.guarded (fst (snapshots j)) (nth 72 assert_ports (0,0)).
Proof.
  intros L. set (st := fst (snapshots j)).
  change (DutTrace.signal st 364028 1 1 -> DutTrace.signal st 364029 1 1).
  intros [_ X]. destruct (DutInput.at_edge _ _ _ _ L) as [d [H [I D]]].
  fold st in H.
  destruct (D _ _ _ Retire.reset_row) as [z [B Z]].
  change (0 <= z < 2) in B. change (sfind 2 (env j) = value 1 z) in Z.
  assert (Y : exists b, z=Z.b2z b).
  { assert (z=0 \/ z=1) as [-> | ->] by lia; [exists false|exists true];reflexivity. }
  destruct Y as [b ->].
  assert (R : rd d st 2 = value 1 (Z.b2z b)) by exact (eq_trans (I _ _ _ Retire.reset_row) Z).
  pose proof (tap_bit d st H 89879 287 110 ltac:(vm_compute;auto)) as F.
  assert (T : PhysicalGuard.read d st 359899 (flag st 89879)).
  { apply (compute _ _ H 359899 1 288 213
      (VExprCond (node 89879) (RV.lit 1 1) (RV.lit 1 0)) _ ltac:(vm_compute;reflexivity)).
    unfold PhysicalGuard.read,rd,ev,node,RV.resize,RV.cast. cbn [evalExpr]. unfold PhysicalGuard.read in F.
    rewrite F. destruct (flag st 89879);reflexivity. }
  assert (U : rd d st 359900 = value 1 (Z.b2z (b && flag st 89879))).
  { apply (compute _ _ H 359900 1 295 222
      (VExprCond (node 2) (node 359899) (RV.lit 1 0)) _ ltac:(vm_compute;reflexivity)).
    unfold PhysicalGuard.read,rd,ev,node,RV.resize,RV.cast. cbn [evalExpr]. unfold rd in R. unfold PhysicalGuard.read in T.
    rewrite R,T. destruct b,(flag st 89879);reflexivity. }
  assert (C : b && flag st 89879 = true).
  { destruct (_ && _) eqn:Q;[reflexivity|].
    assert (P : NS.rhs d st (eqn 364028 (node 359900)) = one 0).
    { unfold NS.rhs,eqn,RV.resize,RV.cast,node. cbn [RV.rhs evalExpr].
      unfold rd in U. now rewrite U. }
    assert (G : row_at outputs 0 144 = Some (eqn 364028 (node 359900))) by (vm_compute;reflexivity).
    pose proof (NS.driver_value _ _ _ _ _ _ _ (expose _ _ H) G eq_refl (output_decl _ _ H _ _ _ G) P) as O.
    change (sfind 364028 st = one 0) in O. rewrite O in X. discriminate X. }
  apply andb_true_iff in C as [B0 A]. subst b. apply Z.eqb_eq in A.
  destruct (PhysicalPc.get _ _ H 58583 8 296 549 ltac:(vm_compute;auto)) as [J K].
  pose proof (EdgeRetire.masked_value d st true _ H R J K) as M.
  rewrite (NpcRob.flush_mask d st H ltac:(lia)) in M.
  apply (WalkPorts.port _ _ H 145 173762 364029 ltac:(vm_compute;reflexivity)).
  apply (compute _ _ H 173762 1 302 825
    (VExprBinOp VBinEq (node 173650) (RV.lit 8 1)) _ ltac:(vm_compute;reflexivity)).
  unfold PhysicalGuard.read,rd,ev,node,RV.resize,RV.cast. cbn [evalExpr]. unfold rd in M. now rewrite M.
Qed.
End FlushValid.
