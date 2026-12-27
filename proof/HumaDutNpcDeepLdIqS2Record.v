From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutSelect HumaDutBus.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
From Huma Require Import HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.

From Huma Require Import HumaDutExLoadResponse.

From Huma Require Import HumaDutTrace HumaDutGuard HumaDutEdge HumaDutCapture HumaDutExLoadMux
 HumaDutReadRoute HumaDutMatchDecodeBus HumaDutRetire.
Import HumaNative.
From Huma Require Import HumaDutInput.
Module NpcDeepLdIqS2Record.
Import ExLoadMux Select.
Record route:=R { old:link; fresh:link; a:link; b:link; c:link; dummy:link }.
Definition owner:=R (L 271575 874 323) (L 328689 809 76) (L 328703 809 225) (L 328704 809 573) (L 328710 810 75) (L 381189 8 593).
Definition key:=R (L 271576 874 324) (L 177350 809 564) (L 328693 810 67) (L 328694 810 161) (L 328705 811 89) (L 381184 8 588).
Definition previous:=R (L 271577 874 325) (L 177349 809 563) (L 328695 810 66) (L 328696 810 160) (L 328706 811 88) (L 381185 8 589).
Definition ok r w:=
 atwidth (old r) w /\ atwidth (fresh r) w /\ input_at (id (dummy r)) (ReadZero.page (dummy r)) (idx (dummy r)) /\
 drives (a r) w (VExprCond (RV.lit 1 1) (op (fresh r)) (op (old r))) /\
 drives (b r) w (VExprCond (node 2) (op (a r)) (op (dummy r))) /\
 drives (c r) w (VExprCond (node 2) (op (b r)) (RV.lit w 0)) /\
 Capture.ff w (direct (old r) w) (direct (c r) w).
Lemma check:ok owner 2 /\ ok key 31 /\ ok previous 1.
Proof. vm_compute;repeat constructor;discriminate. Qed.
Lemma transfer init env s p r w:
 DutTrace.legal init env s (S p) -> 0<w -> ok r w ->
 word (fst(s(S p))) (id (old r))=if MatchDecodeBus.powered (env p) then word (fst(s p)) (id (fresh r)) else 0.
Proof.
 intros L W (O&F&T&A&B&C&U).
 destruct (DutEdge.at_edge _ _ _ _ L) as [d [D E]].
 destruct (DutInput.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [g [H [D1 D2]]].
 assert (P:PhysicalGuard.read g (fst(s p)) 2 (MatchDecodeBus.powered (env p))).
 { destruct (D2 _ _ _ Retire.reset_row) as [z [B0 Z]].
   change (0<=z<2) in B0. change (sfind 2 (env p)=value 1 z) in Z.
   unfold MatchDecodeBus.powered,flag,word. rewrite Z. pose proof (eq_trans (D1 _ _ _ Retire.reset_row) Z) as V.
   assert (z=0 \/ z=1) as [-> | ->] by lia;exact V. }
 pose proof (Capture.capture _ _ _ D E _ _ _ U) as X.
 change (word (fst(s(S p))) (id (old r))=word (fst(s p)) (id (c r))) in X.
 pose proof (ExLoadResponse.conditional _ _ H _ _ _ _ _ _ _ 0 W C P
    (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ B)) ltac:(split;[pose proof (Z.pow_pos_nonneg 2 w ltac:(lia) ltac:(lia));lia|reflexivity])) as N.
 rewrite X,N. destruct (MatchDecodeBus.powered _) eqn:J;[|reflexivity].
 pose proof (ExLoadResponse.conditional _ _ H _ _ _ _ _ true _ _ W A eq_refl
    (PhysicalPc.get _ _ H _ _ _ _ F) (PhysicalPc.get _ _ H _ _ _ _ O)) as Y.
 assert (R2:routed g (fst(s p))).
 { intros l pn n Z. unfold input_at in Z.
   destruct (row_at inputs pn n) as [[j' w' b' a' e']|] eqn:E'; [|contradiction].
   destruct a'; [contradiction|]. change (j'=l) in Z. subst l.
   destruct (D2 _ _ _ E') as [v [_ V]]. eexists. exact (eq_trans (D1 _ _ _ E') V). }
 destruct (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ A)) as [W1 A1].
 pose proof (mux_value _ _ H _ _ _ _ _ _ _ _ B W W1 P A1 (R2 _ _ _ T)) as K.
 rewrite (ExLoadMux.write _ _ H _ _ _ (width_of _ _ _ B) K). exact Y.
Qed.
Lemma reduce d st x y:observed d st -> atwidth x 2 -> drives y 1 (VExprUniOp VUniOr (op x)) ->
 flag st (id y)=negb (word st (id x)=?0).
Proof.
 intros H A D. apply ReadRoute.bit_value with (d:=d).
 destruct (PhysicalPc.get _ _ H _ _ _ _ A) as [B T].
 apply (compute _ _ H _ _ _ _ _ _ D).
 unfold ev,RV.resize,RV.cast,op,node;cbn [evalExpr]. unfold rd in T;rewrite T.
 set (v:=word st (id x)) in *. assert (v=0 \/ v=1 \/ v=2 \/ v=3) as [->|[->|[->| ->]]] by lia;reflexivity.
Qed.
End NpcDeepLdIqS2Record.
