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
Module PipelineLast.
Import NpcDeepJalIbAgePush NpcDeepJalIbUnique.
Lemma marker d st l:observed d st -> 0<=l<8 ->
 StqWrite.cut (NpcDeepJalIbEntry.entry st l) 0 1=1 -> flag st (NpcDeepJalIbEntry.last l)=true.
Proof.
 intros H B. assert (K:located (if l=?7 then 345%nat else 351%nat) (Z.to_nat (Z.min 18 (12+l))) (NpcDeepJalIbEntry.last l) 1).
 { assert (l=0 \/ l=1 \/ l=2 \/ l=3 \/ l=4 \/ l=5 \/ l=6 \/ l=7) as J by lia;destruct J as [ -> | [ -> | [ -> | [ -> | [ -> | [ -> | [ -> | ->]]]]]]];vm_compute;auto. }
 pose proof (proj1 (PhysicalPc.get d st H _ _ _ _ K)) as U.
 unfold NpcDeepJalIbEntry.entry,NpcDeepJalIbEntry.field,ExMulMask.pin.
 cbn [ExMulMask.data ExMulMask.width pick offset key].
 repeat (rewrite StqWrite.cut_split by lia; repeat match goal with |- context [if ?x then _ else _] =>
   let v:=eval vm_compute in x in change x with v; cbn iota end).
 rewrite StqWrite.cut_zero by lia. unfold flag. intro X. apply Z.eqb_eq. now rewrite (Z.mod_small _ _ U) in X.
Qed.
Lemma final d st q:observed d st -> (q<72)%nat -> PipelineLastIb.send st q=1 ->
 q=address st (push st-1) \/ ((64<=q)%nat /\ Z.of_nat (q-64)=push st-1).
Proof.
 intros H Q Y. destruct (NpcDeepJalIbTable.found _ Q) as [N A].
 unfold PipelineLastIb.send,port in Y.
 rewrite (MatchFtqBus.same _ _ _ _ _ (NpcDeepJalIbMux.data _ _ H NpcDeepJalIbTable.pages (route q) ltac:(lia) A)) in Y.
 destruct (trace d st q (route q) H Q ltac:(lia) A (checked_all _ Q)) as [X|(j&X&J&V&D)].
 { rewrite (empty _ _ X) in Y. discriminate. }
 rewrite (NpcDeepJalIbSelected.single _ _ _ X) in Y.
 assert (B:(j<8)%nat) by lia.
 pose proof (PipelineLastRank.rank _ _ H j B V (marker d st (Z.of_nat j) H ltac:(lia) Y)) as R.
 destruct (NpcDeepJalIbSelected.source d st (route q) (Z.of_nat j) H ltac:(lia) A ltac:(rewrite X;now left)) as [_ F].
 rewrite (firing _ _ _ H B),andb_true_iff in F.
 unfold push. rewrite (proj1 F),R. replace (count st j+1-1) with (count st j) by lia.
 unfold destination,target in D. destruct (Nat.ltb q 64) eqn:E.
 - left. unfold address. unfold index in D. now rewrite D,Nat2Z.id.
 - right. apply Nat.ltb_ge in E. auto.
Qed.
Theorem appended init env s j m a h q :
 DutTrace.legal init env s (S(S j)) -> NpcDeepLifeWindow.running env s (S j) ->
 RobEnqueue.active (cycle s (S j)) m -> MatchPipeEdge.rename_time env s (S j)=Some a ->
 NpcDeepJalIbQueue.origin s a m=Some(h,q) ->
 NpcDeepJalIbAgePrefix.last (cycle s (S(S j))) (PipelineLastRob.pos (cycle s (S j)) m)=true ->
 q=address (cycle s h) (push (cycle s h)-1) \/ ((64<=q)%nat /\ Z.of_nat (q-64)=push (cycle s h)-1).
Proof.
 intros L W E A O T. pose proof (PipelineLastRob.appended _ _ _ _ _ _ L W E A T) as Y.
 pose proof (PipelineTimes.rename_bounds _ _ _ _ A) as B.
 destruct (PipelineLastIb.recovered _ _ _ _ _ _ _ (WbRobRetained.prefix _ _ _ _ a L ltac:(lia)) (proj1 E) O) as (J&Q&Z).
 destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ h L ltac:(lia))) as [d H].
 apply (final d _ _ H Q). exact (eq_trans (eq_sym Z) Y).
Qed.
End PipelineLast.
