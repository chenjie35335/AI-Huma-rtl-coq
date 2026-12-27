From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutBus HumaDutInput HumaDutRetire.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge HumaDutReadZero.
From Huma Require Import HumaDutLoadCore.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutReadRoute.

From Huma Require Import HumaDutArbBus.
From Huma Require Import HumaDutExMulCapture HumaDutCapture.
From Huma Require Import HumaDutMatchDecodeBus.

Import ExMulCapture.

From Huma Require Import HumaDutPipelineWriteBits.
Import PipelineWriteBits.
From Huma Require Import HumaDutPipelineWriteValid.
Import PipelineWriteValid.

From Huma Require Import HumaDutGprPermit.
Module PipelineWriteInput.
Lemma current init env s j:DutTrace.legal init env s j -> MatchDecodeBus.powered (env j)=true ->
 exists d, observed d (fst(s j)) /\ routed d (fst(s j)) /\ PhysicalGuard.read d (fst(s j)) 2 true.
Proof.
 intros L P. destruct (DutInput.at_edge _ _ _ _ L) as [d [H [A K]]]. exists d. split;[exact H|]. split.
 - intros f p n U. unfold input_at in U.
   destruct (row_at inputs p n) as [[j' w b a e]|] eqn:E; [|contradiction].
   destruct a; [contradiction|]. change (j'=f) in U. subst f.
   destruct (K _ _ _ E) as [v [_ V]]. eexists. exact (eq_trans (A _ _ _ E) V).
 - destruct (K _ _ _ Retire.reset_row) as [z [B Z]].
   change (0<=z<2) in B. change (sfind 2 (env j) = value 1 z) in Z.
   unfold MatchDecodeBus.powered,flag,word in P. rewrite Z in P.
   pose proof (eq_trans (A _ _ _ Retire.reset_row) Z) as V.
   assert (z=0 \/ z=1) as [-> | ->] by lia;[discriminate|exact V].
Qed.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Hypothesis R:routed d st.
Lemma yes l a k p n: input_at k p n -> drives l 1 (VExprCond (node 2) (op a) (node k)) ->
 atwidth a 1 -> PhysicalGuard.read d st 2 true -> flag st (id l)=flag st (id a).
Proof.
 intros I A B F. destruct (R _ _ _ I) as [u U].
 apply (ReadRoute.bit_value d st). apply (compute _ _ H _ _ _ _ _ _ A).
 pose proof (tap_bit _ _ H _ _ _ B) as X.
 unfold ev,RV.resize,RV.cast,op,node. cbn [evalExpr sfbits]. unfold PhysicalGuard.read in F,X.
 unfold rd in U. rewrite F,X,U. destruct (flag st (id a));reflexivity.
Qed.
Lemma no l a b k p n: input_at k p n -> drives l 1 (VExprCond (op b) (node k) (op a)) ->
 atwidth a 1 -> atwidth b 1 -> flag st (id b)=false -> flag st (id l)=flag st (id a).
Proof.
 intros I A B C F. destruct (R _ _ _ I) as [u U].
 apply (ReadRoute.bit_value d st). apply (compute _ _ H _ _ _ _ _ _ A).
 pose proof (tap_bit _ _ H _ _ _ B) as X. pose proof (tap_bit _ _ H _ _ _ C) as Y.
 rewrite F in Y. unfold ev,RV.resize,RV.cast,op,node. cbn [evalExpr sfbits]. unfold PhysicalGuard.read in X,Y.
 unfold rd in U. rewrite Y,X,U. destruct (flag st (id a));reflexivity.
Qed.
End Circuit.
Lemma queued init env s j i l:
 DutTrace.legal init env s (S j) -> (14<=i<18)%nat ->
 ArbBus.field pending (Z.of_nat i-14) 1=Some (Some (direct l 1)) ->
 waiting (fst(s(S j))) i=true ->
 (0<j)%nat /\ MatchDecodeBus.powered (env j)=true /\ flag (fst(s j)) (id l)=true.
Proof.
 intros L I E T. destruct layout as (_&V&_&_&_&_&_&_&_&N&C).
 destruct (DutEdge.at_edge _ _ _ _ L) as [d [H U]].
 destruct (MatchDecodeBus.reset _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [a [J R]].
 pose proof (Capture.capture _ _ _ H U _ _ _ C) as W.
 change (word (fst(s(S j))) (id oldV)=word (fst(s j)) 327399) in W.
 pose proof (ArbBus.driven _ _ pending 327399 817 32 _ J R V ltac:(vm_compute;auto) N) as Y.
 unfold waiting,nthBit in T. rewrite W,Y in T.
 destruct (MatchDecodeBus.powered (env j)) eqn:X.
 - rewrite (out _ _ _ _ _ H I V eq_refl E) in T.
   split;[|exact (conj eq_refl T)]. clear - L X. destruct j;[rewrite (GprPermit.reset0 _ _ _ _ L) in X;discriminate|lia].
 - rewrite Z.bits_0 in T;discriminate T.
Qed.
End PipelineWriteInput.
