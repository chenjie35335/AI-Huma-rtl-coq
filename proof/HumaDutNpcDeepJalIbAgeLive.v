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

Import ReadZero.

From Huma Require Import HumaDutMatchFront HumaDutMatchDecodeBus.
Import MatchFront.

From Huma Require Import HumaDutMatchPipeEdge.

From Huma Require Import HumaDutNpcDeepJalIbEdge.
Import NpcDeepJalIbEdge MatchDecodeBus.
From Huma Require Import HumaDutNpcDeepJalIbQueue.
Import NpcDeepJalIbQueue MatchPipeEdge.

From Huma Require Import HumaDutNpcDeepJalIbAgePush.
Import NpcDeepJalIbAgePush.
From Huma Require Import HumaDutNpcDeepJalIbAgeDepth.
Import NpcDeepJalIbAgeDepth.
From Huma Require Import HumaDutNpcDeepJalIbAgePop.
Import NpcDeepJalIbAgePop.
From Huma Require Import HumaDutNpcDeepJalIbAgeNext.
Import NpcDeepJalIbAgeNext.
Module NpcDeepJalIbAgeLive.
Definition slot st x:=Z.to_nat ((head st+x) mod 64).
Definition running (env:nat->State) s a:=powered (env a) && negb (clear (cycle s a)).
Definition span (env:nat->State) s h a:=(0<h<=a)%nat /\ forall v,(h<=v<a)%nat -> running env s v=true.
Definition occupied (env:nat->State) s a :=
 let st:=cycle s a in
 tail st=(head st+size st) mod 64 /\
 forall x,0<=x<size st -> exists h, NpcDeepJalIbQueue.last s a (slot st x)=Some h /\ span env s h a.
Lemma preserved a b c n p q: b=(a+n) mod 64 -> c=(n+p-q) mod 128 ->
 (b+p) mod 64=((a+q) mod 64+c) mod 64.
Proof.
 intros -> ->. rewrite Z.add_mod_idemp_l by lia. symmetry.
 assert (T:(a+q) mod 64+(n+p-q) mod 128=(a+n+p)+(-( (a+q)/64)-2*((n+p-q)/128))*64)
 by (pose proof (Z.div_mod (a+q) 64 ltac:(lia));pose proof (Z.div_mod (n+p-q) 128 ltac:(lia));lia).
 rewrite T,Z.mod_add by lia. reflexivity.
Qed.
Lemma maintained init env s j: DutTrace.legal init env s (S j) -> occupied env s (S j).
Proof.
 induction j as [|j IH];intro L;pose proof (transition _ _ _ _ L) as V;cbv zeta in V.
 - destruct V as [A [B C]]. rewrite (begin_reset _ _ _ _ L) in A,B,C.
   unfold occupied. cbv zeta. rewrite A,B,C. cbn [andb]. split;[reflexivity|intros;lia].
 - destruct V as [A [B C]]. set (a:=S j) in *. set (st:=cycle s a) in *. set (nxt:=cycle s (S a)) in *.
   unfold occupied. cbv zeta. fold nxt. rewrite A,B,C.
   destruct (powered (env a) && negb (clear st)) eqn:Y.
   2:{ split;[reflexivity|intros;lia]. }
   pose proof (DutEdge.previous _ _ _ _ L) as P. destruct (IH P) as [T U]. fold st in T,U.
   split;[exact (preserved _ _ _ _ (push st) (pop st) T eq_refl)|].
   intros x X. destruct (Frame.at_edge _ _ _ _ P) as [d D].
   pose proof (fits d st D) as F. unfold depth in X.
   pose proof (Z.mod_le (size st+push st-pop st) 128 ltac:(lia) ltac:(lia)) as M.
   assert (G:slot nxt x=slot st (pop st+x)).
   { unfold slot. rewrite A,Z.add_mod_idemp_l,Z.add_assoc by lia. reflexivity. }
   rewrite G. cbn [NpcDeepJalIbQueue.last].
   destruct (writes (cycle s a) (slot st (pop st+x))) eqn:W.
   + exists a. split;[reflexivity|]. split;[unfold a;lia|]. intros v V. assert (v=a) by lia. subst v. exact Y.
   + assert (J:pop st+x<size st).
     { destruct (Z_lt_ge_dec (pop st+x) (size st));[assumption|].
       pose proof (written d st (pop st+x-size st) D ltac:(lia)) as E.
       unfold address in E. fold (tail st) in E. rewrite T,Z.add_mod_idemp_l in E by lia.
       replace (head st+size st+(pop st+x-size st)) with (head st+(pop st+x)) in E by lia.
       fold (slot st (pop st+x)) in E. fold st in W. congruence. }
     destruct (U (pop st+x) ltac:(lia)) as (h&K&Q&R). exists h. split;[exact K|].
     split;[lia|]. intros v V. destruct (Nat.eq_dec v a);[subst;exact Y|apply R;lia].
Qed.
End NpcDeepJalIbAgeLive.
