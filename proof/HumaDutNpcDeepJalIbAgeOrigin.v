From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutBus.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From Huma Require Import HumaDutReadZero HumaDutPc.
Import Bus ReadZero.

From Huma Require Import HumaDutMatchFtqLogic.

Import MatchFtqBus.

Import ReadZero.

From Huma Require Import HumaDutMatchFront HumaDutWbRobRetained HumaDutNpcDeepJalPath
 HumaDutRobDoneEnqueue HumaDutGprOriginMatch.
Import MatchFront.

From Huma Require Import HumaDutMatchPipeEdge.

From Huma Require Import HumaDutNpcDeepJalIbRead.

From Huma Require Import HumaDutNpcDeepJalIbQueue.
Import NpcDeepJalIbQueue MatchPipeEdge NpcDeepJalPath.

From Huma Require Import HumaDutNpcDeepJalIbOrigin.
Import NpcDeepJalIbOrigin.
From Huma Require Import HumaDutNpcDeepJalIbUnique HumaDutStqFastTypeQBOrigin
 HumaDutStqFastTypeQBPack.

From Huma Require Import HumaDutNpcDeepJalIbAgeDepth.
Import NpcDeepJalIbAgeDepth.

From Huma Require Import HumaDutNpcDeepJalIbAgeNext.
Import NpcDeepJalIbAgeNext.
From Huma Require Import HumaDutNpcDeepJalIbAgeLive.
Import NpcDeepJalIbAgeLive.
Module NpcDeepJalIbAgeOrigin.
Lemma reader m:(m<8)%nat ->
 drives (NpcDeepJalIbRead.addr (NpcDeepJalIbRead.pins_at m)) 6
   (VExprBinOp VBinAdd (node 249998) (RV.lit 6 (Z.of_nat m))).
Proof. do 8 (destruct m;[vm_compute;reflexivity|]);lia. Qed.
Lemma read d st m:observed d st -> (m<8)%nat ->
 position st m=slot st (Z.of_nat m).
Proof.
 intros H M. pose proof (proj2 (PhysicalPc.get _ _ H 249998 6 858 455 ltac:(vm_compute;auto))) as A.
 unfold position,slot,NpcDeepJalIbRead.head,head. f_equal.
 apply (MatchFtqBus.same d st _ 6). split;[apply Z.mod_pos_bound;lia|].
 apply (Frame.compute _ _ H _ _ _ _ _ _ (reader m M)).
 unfold ev,RV.resize,RV.cast,node. cbn [evalExpr]. unfold rd in A. rewrite A.
 change (value 6 (Z.land (((word st 249998 mod 64+Z.of_nat m mod 64) mod 64) mod 64) (Z.ones 6))
          = value 6 ((word st 249998+Z.of_nat m) mod 64)).
 rewrite Z.land_ones,!Z.mod_mod by lia. now rewrite <- Z.add_mod by lia.
Qed.
Theorem queue init env s a m: DutTrace.legal init env s a -> (0<a)%nat -> (m<8)%nat ->
 StqFastTypeQBPack.lane (cycle s a) m=true ->
 exists h i,NpcDeepJalIbQueue.origin s a m=Some (h,i) /\ span env s h a.
Proof.
 intros L A M V. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 pose proof (room d (cycle s a) H _ M V) as W.
 unfold real in W. unfold NpcDeepJalIbQueue.origin. cbv zeta.
 destruct (NpcDeepJalIbQueue.bypass _) eqn:B.
 - exists a,(64+m)%nat. split;[reflexivity|split;[lia|intros;lia]].
 - rewrite (read d (cycle s a) _ H M). destruct a;[lia|].
   destruct (maintained _ _ _ _ L) as [_ Q].
   destruct (Q (Z.of_nat m) ltac:(lia)) as (h&K&T). rewrite K.
   exists h,(slot (cycle s (S a)) (Z.of_nat m)). exact (conj eq_refl T).
Qed.
Theorem available init env s t m a: DutTrace.legal init env s (S t) ->
 RobEnqueue.active (cycle s (S t)) m -> rename_time env s (S t)=Some a ->
 exists h i,NpcDeepJalIbQueue.origin s a m=Some (h,i) /\ span env s h a.
Proof.
 intros L V A. destruct (StqFastTypeQBOrigin.dispatch _ _ _ _ _ L ltac:(lia) V) as (b&B&T&U&_&_&_&D).
 rewrite A in B. inversion B;subst b. assert (Q:(0<a)%nat).
 { destruct a;[rewrite (begin_reset _ _ _ _ L) in U;discriminate|lia]. }
 exact (queue _ _ _ _ _ (WbRobRetained.prefix _ _ _ _ a L ltac:(lia)) Q (proj1 V) D).
Qed.
Definition stable env s k t m :=
 forall a h i, rename_time env s (S t)=Some a ->
 NpcDeepJalIbQueue.origin s a m=Some (h,i) -> intact s h k.
Theorem allocation init env s k t m:DutTrace.legal init env s k -> (t<k)%nat ->
 RobEnqueue.active (cycle s (S t)) m ->
 GprOriginMatch.insn (packet s t m) mod 128=111 ->
 stable env s k t m -> evidence env s k (packet s t m).
Proof.
 intros L T V J S0. apply (NpcDeepJalIbUnique.allocation _ _ _ _ _ _ L T (proj1 V) J).
 intros a A. destruct (available _ _ _ _ _ _ (WbRobRetained.prefix _ _ _ _ (S t) L ltac:(lia)) V A)
   as (h&i&O&[B _]&_).
 exists h,i. exact (conj O (conj B (S0 _ _ _ A O))).
Qed.
End NpcDeepJalIbAgeOrigin.
