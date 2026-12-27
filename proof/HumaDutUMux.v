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
From Huma Require Import HumaDutLdEnable HumaDutPriority.
Import LdEnable.
From Huma Require Import HumaDutLdTrace HumaDutCommit HumaDutCsrEvent HumaDutLoadHistory
  HumaDutLoadFetch HumaDutLoadDecode HumaDutLoadAddress HumaDutNpcFetch.
Import LoadLogic.
From Huma Require Import HumaDutReadTree HumaDutReadRoute HumaDutReadZero.
From Huma Require Import HumaDutPc. Import PhysicalPc.
From Huma Require Import HumaDutLdClass HumaDutResultRd.
From Huma Require Import HumaDutRobWrite HumaDutRobMask HumaDutWritePath HumaDutChecker
 HumaDutFetchLine HumaDutRobFlags HumaDutResultPath.
From Huma Require Import HumaDutSlotsBank0 HumaDutCapture0.
From Huma Require Import HumaDutNoWrite HumaDutResult HumaDutResultCommon HumaDutResultGraph
  HumaDutLdStep HumaDutWbBase HumaDutPrf.
Import NoWrite.
From Huma Require Import HumaDutRdDecode HumaDutRdPlan HumaDutRdLookup HumaDutRdStep.
From Huma Require Import HumaDutUpper.
Import Upper.
Module UMux.
Definition iimm := join 32 12 (node 210915) (node 210895).
Definition simm := join 32 12 (node 211095) (join 12 5 (node 210995) (node 211072)).
Definition bimm := join 32 12 (join 20 1 (node 211620) (node 211216))
  (join 12 5 (join 7 6 (node 211367) (node 211480)) (join 5 1 (node 211596) (RV.lit 1 0))).
Definition jimm := join 32 20 (join 12 1 (node 211802) (node 211676))
  (join 20 11 (join 9 1 (node 211729) (node 211367)) (join 11 1 (node 211778) (RV.lit 1 0))).
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Definition available e := exists z, ev d st e = value 32 z.
Lemma operands : available iimm /\ available simm /\ available bimm /\ available jimm.
Proof.
  unfold available,iimm,simm,bimm,jimm. repeat split; eexists;
  repeat match goal with
  | |- ev _ _ (join ?w ?n _ _) = _ =>
      let a := eval compute in (w-n) in
      refine (join_value d st a n _ _ _ _ ltac:(lia) ltac:(lia) _ _)
  | |- ev _ _ (RV.lit _ _) = _ => reflexivity
  | |- ev _ _ (node ?k) = _ => lazymatch k with
| 210915 => exact (proj2 (PhysicalPc.get _ _ H 210915 20 348 594 ltac:(vm_compute;auto)))
| 210895 => exact (proj2 (PhysicalPc.get _ _ H 210895 12 346 534 ltac:(vm_compute;auto)))
| 211095 => exact (proj2 (PhysicalPc.get _ _ H 211095 20 266 171 ltac:(vm_compute;auto)))
| 210995 => exact (proj2 (PhysicalPc.get _ _ H 210995 7 251 336 ltac:(vm_compute;auto)))
| 211072 => exact (proj2 (PhysicalPc.get _ _ H 211072 5 251 337 ltac:(vm_compute;auto)))
| 211620 => exact (proj2 (PhysicalPc.get _ _ H 211620 19 268 522 ltac:(vm_compute;auto)))
| 211216 => exact (proj2 (PhysicalPc.get _ _ H 211216 1 268 146 ltac:(vm_compute;auto)))
| 211367 => exact (proj2 (PhysicalPc.get _ _ H 211367 1 268 527 ltac:(vm_compute;auto)))
| 211480 => exact (proj2 (PhysicalPc.get _ _ H 211480 6 268 147 ltac:(vm_compute;auto)))
| 211596 => exact (proj2 (PhysicalPc.get _ _ H 211596 4 268 148 ltac:(vm_compute;auto)))
| 211802 => exact (proj2 (PhysicalPc.get _ _ H 211802 11 250 407 ltac:(vm_compute;auto)))
| 211676 => exact (proj2 (PhysicalPc.get _ _ H 211676 1 247 379 ltac:(vm_compute;auto)))
| 211729 => exact (proj2 (PhysicalPc.get _ _ H 211729 8 247 380 ltac:(vm_compute;auto)))
| 211778 => exact (proj2 (PhysicalPc.get _ _ H 211778 10 247 381 ltac:(vm_compute;auto)))
end
  end.
Qed.
Lemma bypass k p n g t e x :
  row_at cells p n = Some (assignment k 32 (VExprCond (node g) e (node t))) ->
  PhysicalGuard.read d st g false -> available e ->
  good d st 32 (node t) x -> good d st 32 (node k) x.
Proof.
  intros R F [y Y] [B X]. split;[exact B|].
  apply (compute _ _ H _ _ _ _ _ _ R). apply resize_same;[lia|exact B|].
  unfold ev. cbn [evalExpr]. fold (ev d st). rewrite X,Y.
  unfold ev,node. cbn [evalExpr]. unfold PhysicalGuard.read in F. rewrite F. reflexivity.
Qed.
Lemma miss k n c f :
  row_at cells 198 n = Some (eqn k (test (RV.lit 32 c) (expr f))) ->
  0 <= c < 2^32 -> ~upper c -> upper (word st 209152) -> PhysicalGuard.read d st k false.
Proof.
  intros T C D A. destruct (mask d st f H) as [x [E X]].
  apply (compute _ _ H _ _ _ _ _ _ T).
  unfold test,ev,RV.resize,RV.cast. cbn [evalExpr sfbits]. unfold ev in E. rewrite E.
  change (ev d st (RV.resize 1 (RV.lit 1 (Z.b2z ((c mod 2^32) =? (x mod 2^32))))) =
          value 1 0).
  rewrite (Z.mod_small _ _ C), (proj2 (Z.eqb_neq _ _));[reflexivity|].
  intros ->. apply D. unfold upper. rewrite Z.mod_mod_divide by (exists 33554432;reflexivity).
  rewrite X. exact A.
Qed.
End Circuit.
End UMux.
