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
From Huma Require Import HumaDutPipelineAdjacentRank HumaDutPipelineFrontContiguous
 HumaDutFrontPacket HumaDutFrontSweep.
Module PipelineAdjacentCursor.
Import PipelineAdjacentRank NpcDeepJalIbAgeNext MatchFtqRead.
Lemma same init env s j i a m b n:DutTrace.legal init env s j ->
 FrontRetired.route env s j i -> FrontRetired.route env s j (S i) ->
 ftq (cycle s j) i=ftq (cycle s j) (S i) ->
 MatchRobPath.retired env s j i=Some(a,m) -> MatchRobPath.retired env s j (S i)=Some(b,n) ->
 exists h,source s j i a m h /\ source s j (S i) b n h.
Proof.
 intros L R S0 F A B.
 destruct (get _ _ _ _ _ _ _ L R A) as [h U].
 destruct (get _ _ _ _ _ _ _ L S0 B) as [k V].
 exists h. split;[exact U|]. assert (h=k).
 { destruct U as (H&X&W&T&_). destruct V as (K&X'&W'&T'&_).
   destruct (Nat.lt_trichotomy h k) as [J|[J|J]];auto.
   - specialize (T k ltac:(lia)). rewrite X,F,<-X' in T. congruence.
   - specialize (T' h ltac:(lia)). rewrite X',<-F,<-X in T'. congruence. }
 now subst k.
Qed.
Lemma packed init env s j q h k t p l:DutTrace.legal init env s j ->
 FrontPacket.path env s j q h k t p -> (l<8)%nat ->
 on (cycle s h) l=true -> count (cycle s h) l=Z.of_nat l.
Proof.
 intros L P B V.
 assert (U:forall m,(m<=l)%nat -> count (cycle s h) m=Z.of_nat m).
 { intros m. induction m as [|m IH];[reflexivity|]. intro M.
   unfold count in *. cbn [RobTally.tally]. rewrite IH by lia.
   rewrite (PipelineFrontContiguous.prefix _ _ _ _ _ _ _ _ _ l m L P B V ltac:(lia)).
   cbn [Z.b2z]. lia. }
 apply U. lia.
Qed.
Theorem step init env s j i a m b n:DutTrace.legal init env s j ->
 FrontRetired.route env s j i -> FrontRetired.route env s j (S i) ->
 ftq (cycle s j) i=ftq (cycle s j) (S i) ->
 MatchRobPath.retired env s j i=Some(a,m) -> MatchRobPath.retired env s j (S i)=Some(b,n) ->
 cursor s b n=(head (cycle s a)+Z.of_nat m+1) mod 64 ->
 lane (cycle s j) (S i)=lane (cycle s j) i+1.
Proof.
 intros L R S0 F A B D.
 destruct (PipelineAdjacentRank.pair _ _ _ _ _ _ _ _ _ L R S0 F A B D) as (h&H&X&[I J]&U&V&E).
 destruct (FrontPacket.origin init env s j (ftq (cycle s j) i) L (ex_intro _ h (conj H (proj1 (proj2 X)))))
    as (r&k&t&p&P).
 assert (r=h).
 { pose proof (proj1 (proj2 (proj2 (proj2 P)))) as Y.
   destruct X as (T&W&Z). destruct Y as (T'&W'&Z').
   destruct (Nat.lt_trichotomy r h) as [O|[O|O]];auto.
   - rewrite (Z' h ltac:(lia)) in W. discriminate.
   - rewrite (Z r ltac:(lia)) in W'. discriminate. }
 subst r.
 rewrite (packed _ _ _ _ _ _ _ _ _ _ L P J V),(packed _ _ _ _ _ _ _ _ _ _ L P I U) in E.
 destruct (same _ _ _ _ _ _ _ _ _ L R S0 F A B) as (z&(_&_&_&_&M&_)&_&_&_&_&N&_).
 lia.
Qed.
End PipelineAdjacentCursor.
