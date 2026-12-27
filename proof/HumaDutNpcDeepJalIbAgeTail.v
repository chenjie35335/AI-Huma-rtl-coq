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

Import Bus.
From Huma Require Import HumaDutEdge.

From Huma Require Import HumaDutMatchFtqLogic.

Import MatchFtqBus.

From Huma Require Import HumaDutLoadCore.
Import LoadLogic.
From Huma Require Import HumaDutCsrIrq.

From Huma Require Import HumaDutMatchFront.
Import MatchFront.
From Huma Require Import HumaDutReadRoute.

From Huma Require Import HumaDutNpcDeepJalIqKeep.
Import NpcDeepJalIqKeep.
From Huma Require Import HumaDutMatchFtqEdge HumaDutMatchFtqMask.
From Huma Require Import HumaDutNpcDeepJalIbFire.

Import NpcDeepJalIbFire.

From Huma Require Import HumaDutNpcDeepJalIbLayout.
Import NpcDeepJalIbLayout.
From Huma Require Import HumaDutNpcDeepJalIbEdge.
Import NpcDeepJalIbEdge.

From Huma Require Import HumaDutRobDoneTally.
From Huma Require Import HumaDutNpcDeepJalIbRank.
Import NpcDeepJalIbRank.

From Huma Require Import HumaDutNpcDeepJalIbAgeReduce.
Import NpcDeepJalIbAgeReduce.
From Huma Require Import HumaDutNpcDeepJalIbAgePush.
Import NpcDeepJalIbAgePush.

From Huma Require Import HumaDutNpcDeepJalIbAgeNext.
Import NpcDeepJalIbAgeNext.
From Huma Require Import HumaDutNpcDeepJalIbAgeLive.
Import NpcDeepJalIbAgeLive.
From Huma Require Import HumaDutFrontTail HumaDutNpcDeepBackLeast.
From Huma Require Import HumaDutNpcDeepJalIbAgeCapacity.
Import NpcDeepJalIbAgeCapacity.
Module NpcDeepJalIbAgeTail.
Fixpoint issued s j:=match j with O=>0|S v=>issued s v+alloc (cycle s v) end.
Definition age s h a:=issued s a-issued s h.
Lemma clock s h a:age s h (S a)=age s h a+alloc (cycle s a).
Proof. unfold age;cbn [issued];lia. Qed.
Lemma range st:0<=alloc st<=1.
Proof. unfold alloc. destruct (MatchFtqBus.enabled _);cbn;lia. Qed.
Lemma count d st : observed d st -> alloc st<=push st.
Proof.
 intro H. pose proof (CsrIrq.land _ _ H 108082 360 183 108053 108076 _ _ ltac:(vm_compute;reflexivity)
   (tap_bit _ _ H 108053 359 240 ltac:(vm_compute;auto)) (tap_bit _ _ H 108076 348 13 ltac:(vm_compute;auto))) as A.
 pose proof (NpcDeepJalIbAgePush.range st) as R. unfold alloc,MatchFtqBus.enabled.
 destruct (flag st 108082) eqn:G;[|cbn;lia].
 rewrite (ReadRoute.bit_value _ _ _ _ A),andb_true_iff,(reduced _ _ H),negb_true_iff,Z.eqb_neq in G.
 destruct G as [Y B].
 destruct (NpcDeepBackLeast.first (NpcDeepJalIqKeep.payload st) 8
   ltac:(rewrite Z.mod_small by exact (proj1 (bits _ _ H));assumption)) as (i&I&F&_).
 rewrite assembled in F by lia.
 assert (V:on st i=true).
 { pose proof (valid_cell _ _ i H I) as W.
   destruct (on st i) eqn:P;[reflexivity|].
   assert (Z:word st (lane (Z.of_nat i))=0) by (apply (MatchFtqBus.same d st _ 1);split;[lia|exact W]).
   rewrite Z in F;discriminate. }
 unfold push. rewrite Y. pose proof (strict _ _ _ I V). pose proof (RobTally.range (on st) i).
 unfold NpcDeepJalIbRank.count in *. cbn [Z.b2z]. lia.
Qed.
Lemma trigger d st i: observed d st -> (i<64)%nat -> writes st i=true -> alloc st=1.
Proof.
 intros H I W. assert (E:valid_pin i=enable i).
 { unfold valid_pin. rewrite (proj2 (Nat.ltb_lt _ _) I). reflexivity. }
 unfold writes in W. rewrite <-E in W. apply (valid _ _ i H ltac:(lia)) in W.
 destruct W as (j&J&X). apply andb_true_iff in X as [F _].
 pose proof (proj2 (allocated _ _ H (Z.of_nat j) ltac:(lia) F)) as P.
 unfold MatchFtqEdge.writes in P. apply andb_true_iff in P as [P _]. unfold alloc. rewrite P. reflexivity.
Qed.
Lemma normal d st : observed d st -> clear st=false -> flag st 89879=false /\ flag st 236994=false.
Proof.
 intro H. pose proof (CsrIrq.lor _ _ H 108109 288 75 89879 236994 _ _ ltac:(vm_compute;reflexivity)
  (tap_bit _ _ H 89879 287 110 ltac:(vm_compute;auto)) (tap_bit _ _ H 236994 849 1022 ltac:(vm_compute;auto))) as Q.
 unfold clear. rewrite (ReadRoute.bit_value _ _ _ _ Q),orb_false_iff. auto.
Qed.
Theorem next init env s a:DutTrace.legal init env s (S a) -> running env s a=true ->
 ftq (cycle s (S a))=(ftq (cycle s a)+alloc (cycle s a)) mod 64.
Proof.
 intros L G. apply andb_true_iff in G as [P C]. apply negb_true_iff in C.
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
 destruct (normal _ _ H C) as [A B].
 unfold ftq,cycle. change (MatchFtqMask.tail (fst (s (S a)))=(word (fst(s a)) 255825+alloc (fst (s a))) mod 64).
 rewrite (FrontTail.update _ _ _ _ L),P. unfold FrontTail.next. now rewrite A,B.
Qed.
End NpcDeepJalIbAgeTail.
