From Huma Require Import HumaDutStore.
From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
From Huma Require Import HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.

From Huma Require Import HumaDutTrace HumaDutEdge.

Import HumaNative.

From Huma Require Import HumaDutStqStaMode HumaDutWalkNext.

From Huma Require Import HumaDutNpcDeepStaTlbRecord HumaDutNpcDeepStaTlbChannel
 HumaDutPtwNextDrobCheck HumaDutPtwNextDrobStep HumaDutPtwNextDrobHistory HumaDutPtwNextDrobRead
 HumaDutPtwNextDrob HumaDutPtwNextDport HumaDutPipelineSv32Store HumaDutStqStaMode HumaDutCapture
 HumaDutMatchFtqLogic.

From Huma Require Import HumaDutNpcDeepStaTlbLast HumaDutNpcDeepStaTlbRoute HumaDutNpcDeepStaTlbPins
 HumaDutMatchDecodeBus HumaDutCsrIrq HumaDutGuard HumaDutReadRoute.
From Huma Require Import HumaDutPipelineDrobCanon HumaDutNpcDeepStaTlbMux HumaDutExLoadResponse HumaDutLoadAddress HumaDutReclaim
 HumaDutPtwNextDPaths HumaDutStqWrite HumaDutStqStaBare HumaDutStqStaResult HumaDutArbKill HumaDutNpcDeepLoadTlbChannel.
From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge HumaDutReadZero.
From Huma Require Import HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutReadRoute.

From Huma Require Import HumaDutExLoadResponse.
From Huma Require Import HumaDutNpcDeepLdIqLsuHasData.
From Huma Require Import HumaDutNpcDeepLdIqLsuValid HumaDutRobFlags.
From Huma Require Import HumaDutNpcDeepLdIqLsuStage.
From Huma Require Import HumaDutPipelineDrobPulse HumaDutPipelineLoadPaMode HumaDutNpcDeepLdIqLsuLaunch.
Module PipelineSyncDrobCode.
Import NativeStore PtwDPaths PipelineDrobPulse.
Lemma one d st x l:observed d st -> atwidth (hi x) 1 -> atwidth (lo x) 1 ->
 drives l 1 (VExprBinOp VBinEq (join 2 1 (op (hi x)) (op (lo x))) (RV.lit 2 1)) ->
 flag st (id(hi x))=true -> flag st (id l)=false.
Proof.
 intros H X Y R F. pose proof (tap_bit _ _ H _ _ _ X) as A. pose proof (tap_bit _ _ H _ _ _ Y) as B.
 assert (M:PhysicalGuard.read d st (id l) false).
 { apply (compute _ _ H _ _ _ _ _ _ R). unfold ev,join,op,node,RV.resize,RV.cast. cbn [evalExpr sfbits].
   unfold PhysicalGuard.read,rd in A,B. rewrite A,B,F. destruct (flag st (id(lo x)));reflexivity. }
 exact (ReadRoute.bit_value _ _ _ _ M).
Qed.
Import NpcDeepLdIqLsuStage.
Definition off_on i:=let x:=row (i-14)%nat in let y:=PipelineLoadPaMode.row i in
 drives (PipelineLoadPaMode.e y) 1 (VExprBinOp VBinEq (join 2 1 (op (hi x)) (op (lo x))) (RV.lit 2 1)) /\
 drives (hit (line1 i)) 1 (la (op (ok x)) (op (PipelineLoadPaMode.e y))) /\
 drives (resp (line1 i)) 1 (la (op (ok x)) (op (eqn x))).
Lemma off_valid i:(14<=i<18)%nat -> off_on i.
Proof.
 intro I. assert (i=14%nat \/ i=15%nat \/ i=16%nat \/ i=17%nat) as [->|[->|[->| ->]]] by lia;vm_compute;repeat constructor;discriminate.
Qed.
Lemma off_status d st i:observed d st -> (14<=i<18)%nat ->
 flag st (id (resp (line1 i)))=true -> flag st (id (hit (line1 i)))=false.
Proof.
 intros H I F. set (x:=row (i-14)%nat) in *.
 assert (W:wiring x) by (apply (proj1 (Forall_forall _ _) wires);apply nth_In;change (i-14<7)%nat;lia).
 destruct W as (_&_&_&_&_&_&B&_&_&T&Y&_&M&_).
 destruct (off_valid i I) as (L&D&E).
 pose proof (tap_bit _ _ H _ _ _ (width_of _ _ _ B)) as X.
 rewrite (ReadRoute.bit_value _ _ _ _ (logical _ _ H _ _ _ _ _ E X (tap_bit _ _ H _ _ _ (width_of _ _ _ T)))) in F.
 pose proof (one _ _ x _ H (width_of _ _ _ M) Y L (high _ _ x H (width_of _ _ _ M) Y T (proj2 (andb_prop _ _ F)))) as U.
 rewrite (ReadRoute.bit_value _ _ _ _ (logical _ _ H _ _ _ _ _ D X (tap_bit _ _ H _ _ _ (width_of _ _ _ L)))),U,andb_false_r. reflexivity.
Qed.
Lemma code d st i:observed d st -> (14<=i<18)%nat ->
 let r:=line1 i in flag st (id (fault r))=true -> word st (id (loc r))=2 /\ pick st 1 (v r)=1.
Proof.
 intros H I r P. destruct (verified i I) as (_&_&_&_&V&A&_&H0&R&_&B&C&D&F&G).
 pose proof (tap_bit _ _ H _ _ _ R) as R0.
 pose proof (RobFlags.bit_at _ _ H _ A) as Y.
 pose proof (logical _ _ H _ _ _ _ _ B (RobFlags.bit_at _ _ H _ V) Y) as X.
 pose proof (logical _ _ H _ _ _ _ _ C X R0) as Z.
 pose proof (ExLoadResponse.conditional _ _ H _ 2 _ _ _ _ 2 1 ltac:(lia) D R0
    ltac:(split;[lia|reflexivity]) ltac:(split;[lia|reflexivity])) as D0.
 pose proof (ExLoadResponse.conditional _ _ H _ 2 _ _ _ _ 0 _ ltac:(lia) F (tap_bit _ _ H _ _ _ H0)
    ltac:(split;[lia|reflexivity]) (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ D))) as F0.
 pose proof (ExLoadResponse.conditional _ _ H _ 2 _ _ _ _ _ 0 ltac:(lia) G Y
    (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ F)) ltac:(split;[lia|reflexivity])) as G0.
 unfold r in *. rewrite G0,F0,D0. rewrite (ReadRoute.bit_value _ _ _ _ Z) in P.
 destruct (andb_prop _ _ P) as [W T].
 destruct (andb_prop _ _ W) as [V0 BX].
 rewrite (off_status _ _ _ H I T),T,BX. split;[reflexivity|now apply Z.eqb_eq].
Qed.
End PipelineSyncDrobCode.
