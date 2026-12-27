From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From Huma Require Import HumaDutReadZero HumaDutPc.
Import Bus ReadZero.
From Huma Require Import HumaDutEdge.

From Huma Require Import HumaDutMatchFtqLogic.

Import MatchFtqBus.

From Huma Require Import HumaDutLoadCore HumaDutStqWrite.
Import LoadLogic.

Import ReadZero.

From Huma Require Import HumaDutMatchFront.
Import MatchFront.
From Huma Require Import HumaDutReclaim.
From Huma Require Import HumaDutMatchHold.
From Huma Require Import HumaDutNpcDeepJalIqStop HumaDutNpcDeepJalIqKeep.
Import NpcDeepJalIqStop NpcDeepJalIqKeep.
Module NpcDeepJalIqHeld.
Definition valid st l:=flag st (lane l)=true.
Definition site l:=L (lane l) (nth (Z.to_nat l) [131;342;345;345;345;345;345;345]%nat 0%nat)
 (nth (Z.to_nat l) [138;35;13;14;15;16;17;18]%nat 0%nat).
Definition now l:=L (fresh l) (nth (Z.to_nat l) [129;338;342;342;342;342;342;342]%nat 0%nat)
 (nth (Z.to_nat l) [827;10;36;37;38;39;40;41]%nat 0%nat).
Definition prior l:=Tap 260569 8 (Some l) 866 6.
Lemma found l:0<=l<8 ->
 drives (site l) 1 (VExprCond (node 158741) (node (fresh l)) (tap_expr 1 (prior l))) /\
 atwidth (now l) 1 /\ proper 1 (prior l).
Proof.
 intros Q. replace l with (Z.of_nat (Z.to_nat l)) by lia. remember (Z.to_nat l) as n.
 do 8 (destruct n;[vm_compute;repeat constructor;discriminate|]);lia.
Qed.
Lemma choice d st l : observed d st -> 0<=l<8 ->
 flag st (lane l)=if MatchHold.ready st then flag st (fresh l) else Z.testbit (word st 260569) l.
Proof.
 intros H B. destruct (found _ B) as (T&A&P).
 pose proof (MatchFtqBus.same d st _ _ _ (LoadLogic.mux d st H _ _ _ _ _ _ _ _ _ _ T ltac:(lia)
  (tap_bit d st H 158741 57 316 ltac:(vm_compute;auto))
  (PhysicalPc.get d st H _ _ _ _ A) (good_tap d st H 1 _ ltac:(lia) P))) as E.
 change (word st (lane l)=if MatchHold.ready st then word st (fresh l) else StqWrite.cut (word st 260569) l 1) in E.
 unfold flag. rewrite E. destruct (MatchHold.ready st);[reflexivity|]. rewrite <-Reclaim.extract by lia. reflexivity.
Qed.
Lemma stored init env s j l: DutTrace.legal init env s (S j) -> 0<=l<8 -> flag (env j) 2=true ->
 Z.testbit (word (cycle s (S j)) 260569) l=flag (cycle s j) (lane l).
Proof.
 intros L B R. destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
 destruct (found _ B) as (T&_).
 pose proof (proj1 (PhysicalPc.get d (cycle s j) H _ _ _ _ (width_of _ _ _ T))) as P.
 change (0<=word (cycle s j) (lane l)<2^1) in P.
 rewrite (edge _ _ _ _ L R),assembled by lia. unfold flag. destruct (ReadZero.bool1 _ P) as [[|] ->];reflexivity.
Qed.
End NpcDeepJalIqHeld.
