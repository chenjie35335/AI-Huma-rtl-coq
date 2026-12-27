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
From Huma Require Import 
 HumaDutFrontPacket HumaDutNpcDeepJalIbAgeTail HumaDutNpcDeepJalIbAgeCapacity HumaDutNpcDeepJalIbEdge.

From Huma Require Import HumaDutNpcDeepJalIbAgePop HumaDutNpcDeepJalIbAgeReduce HumaDutNpcDeepJalIbAgeMatch
 HumaDutNpcDeepJalIbLayout HumaDutNpcDeepJalIbAgeGate HumaDutEdge HumaDutMatchDecodeBus HumaDutStqFastTypeQBPack.
Module PipelineAdjacentPosition.
Import NpcDeepJalIbAgeLive NpcDeepJalIbAgeNext NpcDeepJalIbAgeDepth
 NpcDeepJalIbAgePush NpcDeepJalIbAgePop NpcDeepJalIbAgeCapacity NpcDeepJalIbEdge.
Definition row s a x:=NpcDeepJalIbQueue.last s (S a) (slot (cycle s a) x).
Definition total st:=size st+push st.
Lemma apart d st x:observed d st -> tail st=(head st+size st) mod 64 ->
 total st<=64 -> 0<=x<size st -> writes st (slot st x)=false.
Proof.
 intros H T B X. destruct (writes _ _) eqn:D;[|reflexivity].
 set (r:=slot st x) in *.
 assert (I:(r<64)%nat) by (unfold r,slot;pose proof (Z.mod_pos_bound (head st+x) 64 ltac:(lia));lia).
 assert (G:Nat.ltb r 64=true) by (apply Nat.ltb_lt;lia).
 assert (E:NpcDeepJalIbAgeReduce.valid_pin r=NpcDeepJalIbLayout.enable r).
 { unfold NpcDeepJalIbAgeReduce.valid_pin. now rewrite G. }
 unfold writes in D. rewrite <-E in D.
 apply (NpcDeepJalIbAgeReduce.valid _ _ r H ltac:(lia)) in D.
 destruct D as (j&J&Y). unfold NpcDeepJalIbAgeMatch.live,destination,target,index in Y.
 rewrite (firing _ _ _ H J),G,!andb_true_iff,Z.eqb_eq in Y.
 destruct Y as [[F A] Y]. fold (tail st) in Y.
 unfold r,slot in Y. rewrite T,Z.add_mod_idemp_l,Z2Nat.id in Y by (try lia;pose proof (Z.mod_pos_bound (head st+x) 64 ltac:(lia));lia).
 unfold total,push in B. rewrite F in B.
 pose proof (strict _ _ _ J A). pose proof (RobTally.range (on st) j) as R. fold (NpcDeepJalIbRank.count st j) in R.
 pose proof (Z.div_mod (head st+size st+NpcDeepJalIbRank.count st j) 64 ltac:(lia)) as U.
 pose proof (Z.div_mod (head st+x) 64 ltac:(lia)). rewrite Y in U. lia.
Qed.
Lemma pushed st d x:observed d st -> tail st=(head st+size st) mod 64 ->
 size st<=x<total st -> writes st (slot st x)=true.
Proof.
 intros H T X. unfold total in X.
 pose proof (written d st (x-size st) H ltac:(lia)) as W.
 unfold address in W. fold (tail st) in W. rewrite T,Z.add_mod_idemp_l in W by lia.
 replace (head st+size st+(x-size st)) with (head st+x) in W by lia. exact W.
Qed.
Lemma limits init env s a: DutTrace.legal init env s a -> (0<a)%nat ->
 let st:=cycle s a in tail st=(head st+size st) mod 64 /\ total st<=64 /\ 0<=size st.
Proof.
 intros L A st. destruct a;[lia|]. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 split;[exact (proj1 (maintained _ _ _ _ L))|].
 split;[exact (bound d st H (cap _ _ _ _ L))|exact (proj1 (proj1 (regSize d st H)))].
Qed.
Lemma read init env s a m h q : DutTrace.legal init env s a -> (0<a)%nat -> (m<8)%nat ->
 StqFastTypeQBPack.lane (cycle s a) m=true ->
 NpcDeepJalIbQueue.origin s a m=Some (h,q) ->
 Z.of_nat m<total (cycle s a) /\ row s a (Z.of_nat m)=Some h.
Proof.
 intros L A M V O. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 destruct (limits _ _ _ _ L A) as (T&B&Z).
 pose proof (room d (cycle s a) H _ M V) as R.
 pose proof (NpcDeepJalIbAgePush.range (cycle s a)) as P.
 unfold NpcDeepJalIbQueue.origin in O. cbv zeta in O.
 unfold real in R. unfold row. cbn [NpcDeepJalIbQueue.last].
 destruct (NpcDeepJalIbQueue.bypass _) eqn:Y.
 - injection O as <- _. rewrite (empty d (cycle s a) H),Z.eqb_eq in Y.
   assert (J:size (cycle s a)<=Z.of_nat m<total (cycle s a)) by (unfold total;lia).
   rewrite (pushed (cycle s a) _ _ H T J). exact (conj (proj2 J) eq_refl).
 - rewrite (NpcDeepJalIbAgeOrigin.read d (cycle s a) _ H M) in O.
   rewrite (apart d (cycle s a) (Z.of_nat m) H T B ltac:(lia)).
   split;[unfold total;lia|].
   destruct (NpcDeepJalIbQueue.last _ _ _) as [v|] eqn:E;[injection O as -> _;reflexivity|discriminate].
Qed.
End PipelineAdjacentPosition.
