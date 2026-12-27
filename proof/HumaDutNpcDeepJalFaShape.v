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

From Huma Require Import HumaDutLoadCore.
Import LoadLogic.
From Huma Require Import HumaDutPtabCount HumaDutMatchFront.
From Huma Require Import HumaDutMatchPipeEdge HumaDutMatchDecodeBus HumaDutReadRoute HumaDutCsrIrq.
Import MatchFront.
From Huma Require Import HumaDutFaCount HumaDutFaSafe HumaDutFaFlow HumaDutFrontBalance
 HumaDutRobDoneGrant.
Import FaCount MatchDecodeBus.
From Huma Require Import HumaDutNpcDeepJalFaPointers.
Import NpcDeepJalFaPointers.
Module NpcDeepJalFaShape.
Definition removed st:=if PtabCount.clear st then size st else Z.b2z (take st).
Lemma no_replace d st:observed d st -> drop st=true -> push st=false.
Proof.
 intros H D. rewrite (FaFlow.dropped _ _ H),!andb_true_iff in D. destruct D as (((A&_)&B)&_).
 apply negb_true_iff in B.
 pose proof (tap_bit d st H 168218 335 492 ltac:(vm_compute;auto)) as R. rewrite A in R.
 pose proof (RobGrant.logical_not d st H 168242 339 848 168218 _ ltac:(vm_compute;reflexivity) R) as N.
 pose proof (CsrIrq.land d st H 168243 343 687 172945 168242 _ _ ltac:(vm_compute;reflexivity)
   (tap_bit _ _ H 172945 57 326 ltac:(vm_compute;auto)) N) as X.
 pose proof (CsrIrq.land d st H 168246 356 420 168243 168245 _ _ ltac:(vm_compute;reflexivity)
  X (tap_bit _ _ H 168245 355 589 ltac:(vm_compute;auto))) as Y.
 pose proof (tap_bit d st H 158763 105 647 ltac:(vm_compute;auto)) as M.
 pose proof (CsrIrq.land d st H 168247 357 419 168246 158763 _ _ ltac:(vm_compute;reflexivity) Y M) as F.
 pose proof (CsrIrq.land d st H 168249 358 406 168247 168248 _ _ ltac:(vm_compute;reflexivity)
  F (tap_bit _ _ H 168248 115 246 ltac:(vm_compute;auto))) as G.
 pose proof (CsrIrq.land d st H 168250 110 152 158763 158743 _ _ ltac:(vm_compute;reflexivity)
   M (PtabCount.clearing _ _ H)) as J.
 pose proof (CsrIrq.lor d st H 168251 359 167 168249 168250 _ _ ltac:(vm_compute;reflexivity) G J) as E.
 rewrite (FaFlow.issue d st H),(ReadRoute.bit_value _ _ _ _ E),B.
 destruct (flag st 172945),(flag st 158763);reflexivity.
Qed.
Lemma bounds init env s j:DutTrace.legal init env s (S j) ->
 0<=size (cycle s (S j))<16.
Proof.
 intro L. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 pose proof (proj1 (FrontBalance.capacity _ _ _ _ L)).
 pose proof (proj1 (FrontBalance.sizes _ _ H)). unfold cycle. lia.
Qed.
Lemma numbers d st:observed d st -> 0<=size st<16 ->
 0<=removed st /\ removed st+Z.b2z (drop st)<=size st /\
 count st=size st+Z.b2z (push st)-removed st-Z.b2z (drop st).
Proof.
 intros H U. rewrite (FaSafe.update _ _ H ltac:(lia)),<- (FaFlow.issue d st H).
 unfold removed. destruct (PtabCount.clear st) eqn:C.
 - pose proof (FaFlow.dropped _ _ H) as D. rewrite C,andb_false_r in D. cbn in D. rewrite D. cbn [Z.b2z]. lia.
 - pose proof (FaSafe.bound _ _ H C). destruct (take st);cbn [Z.b2z] in *;lia.
Qed.
Definition shape st:=wp st=(rp st+size st) mod 16.
Lemma move d st:observed d st -> shape st ->
 hd st=(rp st+removed st) mod 16.
Proof. intros H S0. unfold hd,removed. destruct (PtabCount.clear st);[exact S0|reflexivity]. Qed.
Theorem aligned init env s j:DutTrace.legal init env s (S j) -> shape (cycle s (S j)).
Proof.
 induction j as [|j IH];intro L;destruct (transition _ _ _ _ L) as [C [R W]];unfold shape;rewrite W,R,C.
 - rewrite (MatchPipeEdge.begin_reset _ _ _ _ L). reflexivity.
 - destruct (powered _);[|reflexivity]. pose proof (DutEdge.previous _ _ _ _ L) as P.
   destruct (Frame.at_edge _ _ _ _ P) as [d H]. specialize (IH P).
   rewrite (move d (cycle s (S j)) H IH),(proj2 (proj2 (numbers d (cycle s (S j)) H (bounds _ _ _ _ P)))).
   unfold tl. unfold shape in IH. rewrite IH,Z.add_mod_idemp_l by lia.
   replace ((rp (cycle s (S j))+size (cycle s (S j))) mod 16 - Z.b2z (drop (cycle s (S j)))+Z.b2z (push (cycle s (S j)))) with ((rp (cycle s (S j))+size (cycle s (S j))) mod 16 + (Z.b2z (push (cycle s (S j)))-Z.b2z (drop (cycle s (S j))))) by lia.
   rewrite Z.add_mod_idemp_l by lia. f_equal. lia.
Qed.
End NpcDeepJalFaShape.
