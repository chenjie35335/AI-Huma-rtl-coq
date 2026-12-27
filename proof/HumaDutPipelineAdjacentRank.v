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

From Huma Require Import HumaDutPc.
Import Bus.

From Huma Require Import HumaDutMatchFtqLogic.

Import MatchFtqBus.

From Huma Require Import HumaDutLoadCore HumaDutStqWrite.
Import LoadLogic.
From Huma Require Import HumaDutExMulMask.

From Huma Require Import HumaDutMatchFront HumaDutWbRobRetained HumaDutRobDoneEnqueue.
Import MatchFront.

From Huma Require Import HumaDutMatchPipeEdge.
Import ExMulMask.
From Huma Require Import HumaDutNpcDeepJalIbEntry.
Import NpcDeepJalIbEntry.
From Huma Require Import HumaDutNpcDeepJalIbMux.
Import NpcDeepJalIbMux.
From Huma Require Import HumaDutNpcDeepJalIbTable HumaDutNpcDeepJalIbSelected.
Import NpcDeepJalIbTable NpcDeepJalIbSelected.

From Huma Require Import HumaDutNpcDeepJalIbQueue.
Import NpcDeepJalIbQueue MatchPipeEdge.

From Huma Require Import HumaDutNpcDeepJalIbRank.
Import NpcDeepJalIbRank.
From Huma Require Import HumaDutNpcDeepJalIbCompare.
Import NpcDeepJalIbCompare.
From Huma Require Import HumaDutPipelineLastRob HumaDutPipelineLastIb HumaDutPipelineLastRank
 HumaDutNpcDeepJalIbUnique HumaDutNpcDeepJalIbAgePush HumaDutNpcDeepJalIbEntry HumaDutPipelineTimes HumaDutNpcDeepLifeWindow HumaDutNpcDeepJalIbAgePrefix HumaDutRobDoneEnqueue HumaDutWbRobRetained.
From Huma Require Import HumaDutMatchFtqOrigin HumaDutFrontRetired HumaDutPipelineValid HumaDutMatchDecodeBus
 HumaDutMatchRobPath HumaDutMatchFtqRead HumaDutMatchFtqEdge HumaDutNpcDeepJalIbOrigin
 HumaDutNpcDeepJalIbAgeLive HumaDutNpcDeepJalIbAgeOrigin HumaDutNpcDeepJalIbAgeNext
 HumaDutNpcDeepJalIbAgeDepth HumaDutRobDoneTally.
Module PipelineAdjacentRank.
Import NpcDeepJalIbAgeLive NpcDeepJalIbAgeNext NpcDeepJalIbAgeDepth MatchFtqRead.
Definition cursor s a m:=(head (cycle s a)+Z.of_nat m) mod 64.
Lemma locate init env s a m h q x:
 DutTrace.legal init env s a -> (0<a)%nat -> (m<8)%nat ->
 NpcDeepJalIbQueue.origin s a m=Some (h,q) ->
 destination (cycle s h) q x=target q ->
 (tail (cycle s h)+count (cycle s h) x) mod 64=cursor s a m.
Proof.
 intros L A M O D. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 unfold NpcDeepJalIbQueue.origin in O. cbv zeta in O.
 unfold destination,target,index in D. fold (tail (cycle s h)) in D.
 destruct (NpcDeepJalIbQueue.bypass (cycle s a)) eqn:B.
 - injection O as E F. subst h q.
   change (destination (cycle s a) (64+m) x=target (64+m)) in D. unfold destination,target in D. rewrite (proj2 (Nat.ltb_ge (64+m) 64) ltac:(lia)) in D.
   rewrite (NpcDeepJalIbAgeDepth.empty d (cycle s a) H),Z.eqb_eq in B.
   destruct a;[lia|]. pose proof (proj1 (maintained _ _ _ _ L)) as T.
   rewrite B,Z.add_0_r in T. rewrite T,Z.add_mod_idemp_l,D by lia.
   replace (64+m-64)%nat with m by lia. reflexivity.
 - rewrite (NpcDeepJalIbAgeOrigin.read d (cycle s a) _ H M) in O.
   destruct (NpcDeepJalIbQueue.last _ _ _) as [k|] eqn:X;[|discriminate].
   injection O as E F. subst k q.
   assert (P:0<=cursor s a m<64) by (apply Z.mod_pos_bound;lia).
   unfold slot in D. fold (cursor s a m) in D.
   rewrite (proj2 (Nat.ltb_lt (Z.to_nat (cursor s a m)) 64) ltac:(lia)),Z2Nat.id in D by lia. exact D.
Qed.
Definition source s j i a m h:=
 let st:=cycle s j in let u:=cycle s h in let x:=Z.to_nat (lane st i) in
 (0<h<j)%nat /\ word u 255825=ftq st i /\ MatchFtqEdge.writes u (word u 255825)=true /\
 NpcDeepJalIbOrigin.intact s h j /\ 0<=lane st i<8 /\ on u x=true /\
 (tail u+count u x) mod 64=cursor s a m.
Lemma get init env s j i a m:DutTrace.legal init env s j ->
 FrontRetired.route env s j i -> MatchRobPath.retired env s j i=Some(a,m) ->
 exists h,source s j i a m h.
Proof.
 intros L (b&n&h&q&R&(N&Y&Z)&O&P&T) A.
 rewrite A in R. injection R as E F. subst b n.
 destruct (MatchRobPath.bounds _ _ _ _ _ _ A) as [M B].
 pose proof (WbRobRetained.prefix _ _ _ _ a L ltac:(lia)) as K.
 destruct (FrontRetired.select _ _ _ _ _ _ _ K M O N) as (l&H&G&V&W&C).
 rewrite C in Y,Z. change (word (cycle s h) 255825=ftq (cycle s j) i) in Y.
 change (l=lane (cycle s j) i) in Z. subst l.
 destruct (NpcDeepJalIbQueue.recovered _ _ _ _ _ _ _ K M O) as (_&I&Q).
 destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ h L ltac:(lia))) as [d D].
 assert (X:exists l,NpcDeepJalIbSelected.selects (cycle s h) q l).
 { destruct N as [N|U].
   - apply (NpcDeepJalIbSelected.nonzero _ _ _ D I (NpcDeepJalIbUnique.onehot _ _ _ D I)).
     intro X. apply N. rewrite Q. unfold send. unfold cycle in *. rewrite X. apply MatchDecodeBus.zero.
   - exact (PipelineValid.selected _ _ _ _ _ _ _ K M O U). }
 destruct X as [l X]. pose proof (NpcDeepJalIbSelected.selected _ _ _ _ D I X) as (_&_&_&U).
 pose proof (f_equal snd (eq_trans (eq_sym C) (eq_trans Q U))) as Eq.
 change (lane (cycle s j) i=l) in Eq. subst l.
 destruct (NpcDeepJalIbTable.found _ I) as [J R0].
 destruct (NpcDeepJalIbUnique.trace d (cycle s h) q (NpcDeepJalIbTable.route q) D I ltac:(lia) R0 (checked_all _ I))
  as [Empty|(r&Sel&Bound&Act&Dest)].
 { unfold NpcDeepJalIbSelected.selects in X. unfold cycle in *. congruence. }
 unfold NpcDeepJalIbSelected.selects in X. change (chosen (cycle s h) (NpcDeepJalIbTable.route q)=[Z.of_nat r]) in Sel.
 rewrite X in Sel. injection Sel as E.
 exists h. unfold source. cbv zeta. split;[lia|]. split;[exact Y|]. split;[exact W|].
 split;[exact T|]. split;[exact G|]. rewrite E,Nat2Z.id. split;[exact Act|].
 exact (locate _ _ _ _ _ _ _ _ K ltac:(lia) M O Dest).
Qed.
Theorem pair init env s j i a m b n:DutTrace.legal init env s j ->
 FrontRetired.route env s j i -> FrontRetired.route env s j (S i) ->
 ftq (cycle s j) i=ftq (cycle s j) (S i) ->
 MatchRobPath.retired env s j i=Some(a,m) -> MatchRobPath.retired env s j (S i)=Some(b,n) ->
 cursor s b n=(head (cycle s a)+Z.of_nat m+1) mod 64 ->
 exists h,(0<h<j)%nat /\ MatchFtqOrigin.last_write s j (ftq (cycle s j) i) h /\ let u:=cycle s h in let x:=Z.to_nat (lane (cycle s j) i) in
 let y:=Z.to_nat (lane (cycle s j) (S i)) in
 (x<8 /\ y<8)%nat /\ on u x=true /\ on u y=true /\ count u y=count u x+1.
Proof.
 intros L R S0 F A B D.
 destruct (get _ _ _ _ _ _ _ L R A) as (h&H&X&W&T&G&P&Y).
 destruct (get _ _ _ _ _ _ _ L S0 B) as (k&K&X'&W'&T'&G'&P'&Y').
 assert (h=k).
 { destruct (Nat.lt_trichotomy h k) as [J|[J|J]];auto.
   - specialize (T k ltac:(lia)). rewrite X,F,<-X' in T. congruence.
   - specialize (T' h ltac:(lia)). rewrite X',<-F,<-X in T'. congruence. }
 subst k. exists h. split;[exact H|]. split. { rewrite <-X. exact (conj (proj2 H) (conj W T)). } cbv zeta. split;[lia|]. split;[exact P|]. split;[exact P'|].
 rewrite D,<-(Z.add_mod_idemp_l (head (cycle s a)+Z.of_nat m) 1 64) in Y' by lia. fold (cursor s a m) in Y'.
 rewrite <-Y,Z.add_mod_idemp_l in Y' by lia.
 set (u:=cycle s h) in *. set (x:=Z.to_nat (lane (cycle s j) i)) in *.
 set (y:=Z.to_nat (lane (cycle s j) (S i))) in *.
 pose proof (RobTally.range (on u) x) as U. pose proof (RobTally.range (on u) y) as V.
 fold (count u x) in U. fold (count u y) in V.
 pose proof (Z.div_mod (tail u+count u y) 64 ltac:(lia)) as E.
 pose proof (Z.div_mod (tail u+count u x+1) 64 ltac:(lia)) as E'.
 rewrite Y' in E. lia.
Qed.
End PipelineAdjacentRank.
