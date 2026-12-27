From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaNative.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
Import Frame.
From Huma Require Import HumaDutBus.
Import Bus.
From Huma Require Import HumaDutLoadCore HumaDutReadRoute.
From Huma Require Import HumaDutPtwNext HumaDutReadZero HumaDutPc.

Import ReadZero LoadLogic PtwNext.

From Huma Require Import HumaDutPtwNextAddress.
Import PtwAddress.

From Huma Require Import HumaDutExLoadResponse.

Module PipelineWriteArbiter.
Definition icache st:=flag st 330521 && negb (word st 271575 =? 1).
Definition walk st:=flag st 328500 && negb (word st 271575 =? 2).
Definition selected st:=if icache st then 1 else if walk st then 2 else 0.
Section Gate.
Variables d st:State.
Hypotheses (H:observed d st) (U:routed d st).
Lemma gates:flag st 177397=icache st /\ flag st 177399=walk st.
Proof.
 pose proof (land d st H 177397 521 134 (node 330521) (node 177396) _ _
   ltac:(vm_compute;reflexivity) (tap_bit _ _ H 330521 519 4 ltac:(vm_compute;auto))
   (tap_bit _ _ H 177396 15 257 ltac:(vm_compute;auto))) as A.
 pose proof (land d st H 177399 808 804 (node 328500) (node 177398) _ _
   ltac:(vm_compute;reflexivity) (tap_bit _ _ H 328500 808 518 ltac:(vm_compute;auto))
   (tap_bit _ _ H 177398 15 258 ltac:(vm_compute;auto))) as B.
 destruct (PhysicalPc.get _ _ H 271575 2 874 323 ltac:(vm_compute;auto)) as [X Y].
 change (0<=word st 271575<4) in X. unfold ev,node in Y;cbn [evalExpr] in Y.
 rewrite (ReadRoute.bit_value _ _ _ _ A),(ReadRoute.bit_value _ _ _ _ B).
 unfold icache,walk. split; f_equal; apply ReadRoute.bit_value with (d:=d).
 - apply (compute _ _ H 177396 1 15 257 (VExprBinOp VBinNEq (node 271575) (RV.lit 2 1)) _ ltac:(vm_compute;reflexivity)).
   unfold ev,node,RV.resize,RV.cast. cbn [evalExpr]. unfold rd in Y. rewrite Y.
   destruct (word st 271575 =? 1) eqn:E;[apply Z.eqb_eq in E;rewrite E;reflexivity|].
   apply Z.eqb_neq in E. assert (word st 271575=0 \/ word st 271575=2 \/ word st 271575=3) as [->|[->| ->]] by lia;reflexivity.
 - apply (compute _ _ H 177398 1 15 258 (VExprBinOp VBinNEq (node 271575) (RV.lit 2 2)) _ ltac:(vm_compute;reflexivity)).
   unfold ev,node,RV.resize,RV.cast. cbn [evalExpr]. unfold rd in Y. rewrite Y.
   destruct (word st 271575 =? 2) eqn:E;[apply Z.eqb_eq in E;rewrite E;reflexivity|].
   apply Z.eqb_neq in E. assert (word st 271575=0 \/ word st 271575=1 \/ word st 271575=3) as [->|[->| ->]] by lia;reflexivity.
Qed.
Lemma result:word st 328689=selected st.
Proof.
 unfold selected. rewrite <- (proj1 gates),<- (proj2 gates).
 pose proof (tap_bit _ _ H 177397 521 134 ltac:(vm_compute;auto)) as A.
 assert (Y:row_at cells 809 76 = Some (assignment 328689 2
    (VExprCond (node 177397) (RV.lit 2 1) (node 328688)))) by (vm_compute;reflexivity).
 destruct (flag st 177397).
 - exact (ExLoadResponse.conditional _ _ H (L 328689 809 76) 2 (node 177397) (RV.lit 2 1) (node 328688) true 1 _ ltac:(lia) Y A
     ltac:(split;[lia|reflexivity]) (PhysicalPc.get _ _ H 328688 2 808 980 ltac:(vm_compute;auto))).
 - pose proof (tap_bit _ _ H 177399 808 804 ltac:(vm_compute;auto)) as M.
   pose proof (LoadLogic.mux _ _ H 328687 808 960 2 177399 (RV.lit 2 2) (RV.lit 2 0)
       _ 2 0 ltac:(vm_compute;reflexivity) ltac:(lia) M
       ltac:(split;[lia|reflexivity]) ltac:(split;[lia|reflexivity])) as B.
   pose proof (inactive _ _ H U 328688 808 980 177397 381182 328687 586 2 _
      ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(vm_compute;reflexivity) A B) as C.
   exact (ExLoadResponse.conditional _ _ H (L 328689 809 76) 2 (node 177397) (RV.lit 2 1) (node 328688) false 1 _ ltac:(lia) Y A ltac:(split;[lia|reflexivity]) C).
Qed.
End Gate.
End PipelineWriteArbiter.
