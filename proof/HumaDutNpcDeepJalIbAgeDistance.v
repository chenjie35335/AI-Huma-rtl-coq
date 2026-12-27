From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From Huma Require Import HumaDutReadZero.
Import ReadZero.
From Huma Require Import HumaDutEdge.

From Huma Require Import HumaDutMatchFtqLogic.

Import MatchFtqBus.

Import ReadZero.

From Huma Require Import HumaDutMatchFront HumaDutMatchDecodeBus.
Import MatchFront.

From Huma Require Import HumaDutMatchFtqEdge.
From Huma Require Import HumaDutMatchPipeEdge.

From Huma Require Import HumaDutNpcDeepJalIbEdge.
Import NpcDeepJalIbEdge MatchDecodeBus.
From Huma Require Import HumaDutNpcDeepJalIbQueue.
Import NpcDeepJalIbQueue MatchPipeEdge.

From Huma Require Import HumaDutNpcDeepJalIbOrigin.
Import NpcDeepJalIbOrigin.
From Huma Require Import HumaDutStqFastTypeQBPack.

From Huma Require Import HumaDutNpcDeepJalIbAgePush.
Import NpcDeepJalIbAgePush.
From Huma Require Import HumaDutNpcDeepJalIbAgeDepth.
Import NpcDeepJalIbAgeDepth.
From Huma Require Import HumaDutNpcDeepJalIbAgePop.
Import NpcDeepJalIbAgePop.
From Huma Require Import HumaDutNpcDeepJalIbAgeNext.
Import NpcDeepJalIbAgeNext.
From Huma Require Import HumaDutNpcDeepJalIbAgeLive.
Import NpcDeepJalIbAgeLive.
From Huma Require Import HumaDutNpcDeepJalIbAgeOrigin.
From Huma Require Import HumaDutNpcDeepJalIbAgeCapacity.
Import NpcDeepJalIbAgeCapacity.
From Huma Require Import HumaDutNpcDeepJalIbAgeTail.
Import NpcDeepJalIbAgeTail.
Module NpcDeepJalIbAgeDistance.
Definition reaches s h a:=
 ftq (cycle s a)=(ftq (cycle s h)+age s h a) mod 64.
Definition safe s h a b:=(0<h<a)%nat /\ 1<=age s h a<=b /\
 alloc (cycle s h)=1 /\ reaches s h a /\ intact s h a.
Lemma separated st x d:ftq st=(x+d) mod 64 -> 0<d -> d+alloc st<=64 ->
 MatchFtqEdge.writes st x=false.
Proof.
 intros Q R B. unfold MatchFtqEdge.writes,alloc in *.
 destruct (MatchFtqBus.enabled st) eqn:E;[|reflexivity]. cbn [Z.b2z] in B.
 change ((x=?ftq st)=false). apply Z.eqb_neq. intro X. rewrite <-X in Q.
 pose proof (Z.div_mod (x+d) 64 ltac:(lia)). rewrite <-Q in H. lia.
Qed.
Lemma step init env s a h b b':
 DutTrace.legal init env s (S a) -> running env s a=true ->
 safe s h a b -> b+alloc (cycle s a)<=b' -> b'<=64 -> safe s h (S a) b'.
Proof.
 intros L Y (N&A&F&R&U) B C. pose proof (range (cycle s a)).
 split;[lia|]. split;[rewrite clock;lia|]. split;[exact F|]. split.
 - unfold reaches in *. rewrite (next _ _ _ _ L Y),R,clock,Z.add_mod_idemp_l by lia.
   rewrite Z.add_assoc. reflexivity.
 - intros v V. destruct (Nat.eq_dec v a) as [->|K];[exact (separated _ _ _ R ltac:(lia) ltac:(lia))|apply U;lia].
Qed.
Lemma held init env s j: DutTrace.legal init env s (S j) ->
 let st:=cycle s (S j) in forall h x,0<=x<size st ->
 NpcDeepJalIbQueue.last s (S j) (slot st x)=Some h ->
 safe s h (S j) (size st-x).
Proof.
 induction j as [|j IH];intro L;pose proof (transition _ _ _ _ L) as V;cbv zeta in V |- *.
 - destruct V as [_ [_ C]]. rewrite (begin_reset _ _ _ _ L) in C.
   rewrite C. cbn [andb]. intros h x X. lia.
 - destruct V as [A [B C]]. set (a:=S j) in *. set (st:=cycle s a) in *. set (nxt:=cycle s (S a)) in *.
   intros h x X. destruct (powered (env a) && negb (clear st)) eqn:Y;[|lia].
   pose proof (DutEdge.previous _ _ _ _ L) as P.
   destruct (Frame.at_edge _ _ _ _ P) as [d D].
   pose proof (fits d st D) as F. pose proof (cap _ _ _ _ P) as K. fold a st in K.
   destruct (advance d st D K) as [J M].
   assert (G:slot nxt x=slot st (pop st+x)).
   { unfold slot. rewrite A,Z.add_mod_idemp_l,Z.add_assoc by lia. reflexivity. }
   rewrite G. cbn [NpcDeepJalIbQueue.last]. fold st.
   destruct (writes st (slot st (pop st+x))) eqn:W.
   + intro E. injection E as E. subst h.
     assert (Z:alloc st=1).
     { exact (trigger d st (slot st (pop st+x)) D ltac:(unfold slot;pose proof
          (Z.mod_pos_bound (head st+(pop st+x)) 64 ltac:(lia));lia) W). }
     split;[unfold a;lia|]. rewrite clock. fold st.
     assert (Z0:age s a a=0) by (unfold age;lia).
     split;[lia|]. split;[exact Z|]. split;[unfold reaches;rewrite (next _ _ _ _ L Y),clock,Z0,Z.add_0_l;reflexivity|unfold intact;intros;lia].
   + assert (J0:pop st+x<size st).
     { destruct (Z_lt_ge_dec (pop st+x) (size st));[assumption|].
       pose proof (written d st (pop st+x-size st) D ltac:(lia)) as E.
       pose proof (proj1 (maintained _ _ _ _ P)) as T. fold a st in T.
       unfold address in E. fold (tail st) in E. rewrite T,Z.add_mod_idemp_l in E by lia.
       replace (head st+size st+(pop st+x-size st)) with (head st+(pop st+x)) in E by lia.
       fold (slot st (pop st+x)) in E. congruence. }
     intro O. pose proof (NpcDeepJalIbAgeTail.count d st D).
     apply (step _ _ _ _ h (size st-(pop st+x)) _ L Y).
     * exact (IH P h (pop st+x) ltac:(lia) O).
     * fold st;lia.
     * lia.
Qed.
Theorem distance init env s a m h i: DutTrace.legal init env s a -> (0<a)%nat -> (m<8)%nat ->
 StqFastTypeQBPack.lane (cycle s a) m=true ->
 NpcDeepJalIbQueue.origin s a m=Some(h,i) ->
 h=a \/ safe s h a (size (cycle s a)-Z.of_nat m).
Proof.
 intros L A M V. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 pose proof (room d (cycle s a) H _ M V) as W.
 unfold real in W. unfold NpcDeepJalIbQueue.origin. cbv zeta.
 destruct (NpcDeepJalIbQueue.bypass _) eqn:B.
 - intro E. inversion E;auto.
 - rewrite (NpcDeepJalIbAgeOrigin.read d (cycle s a) _ H M). destruct a;[lia|].
   destruct (NpcDeepJalIbQueue.last _ _ _) eqn:E;[|discriminate].
   intro Q. inversion Q;subst. right. exact (held _ _ _ _ L _ (Z.of_nat m) ltac:(lia) E).
Qed.
End NpcDeepJalIbAgeDistance.
