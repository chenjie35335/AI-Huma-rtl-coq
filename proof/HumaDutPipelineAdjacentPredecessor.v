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
From Huma Require Import HumaDutPipelineAdjacentRank HumaDutPipelineAdjacentCursor HumaDutPipelineFrontContiguous
 HumaDutFrontPacket HumaDutNpcDeepJalIbAgeTail HumaDutNpcDeepJalIbAgeCapacity HumaDutNpcDeepJalIbEdge.
Module PipelineAdjacentPredecessor.
Import NpcDeepJalIbAgeLive NpcDeepJalIbAgeNext NpcDeepJalIbAgeDepth MatchFtqRead PipelineAdjacentRank.
Lemma earlier init env s j i a m h :
 DutTrace.legal init env s j -> source s j i a m h ->
 let u:=cycle s h in let l:=lane (cycle s j) i in
 (exists k t p,FrontPacket.path env s j (ftq (cycle s j) i) h k t p) /\
 cursor s a m=(tail u+l) mod 64 /\
 l<NpcDeepJalIbAgePush.push u /\
 (0<l -> NpcDeepJalIbEdge.writes u (Z.to_nat ((cursor s a m-1) mod 64))=true /\
   on u (Z.to_nat (l-1))=true).
Proof.
 intros L (H&X&W&T&G&P&Y) u l.
 assert (M:MatchFtqOrigin.last_write s j (ftq (cycle s j) i) h).
 { rewrite <-X. exact (conj (proj2 H) (conj W T)). }
 destruct (FrontPacket.origin init env s j (ftq (cycle s j) i) L (ex_intro _ h (conj H (proj1 (proj2 M))))) as (r&k&t&p&D).
 assert (r=h).
 { pose proof (proj1 (proj2 (proj2 (proj2 D)))) as B.
   destruct M as (O&E&F). destruct B as (O'&E'&F').
   destruct (Nat.lt_trichotomy r h) as [I|[I|I]];auto.
   - rewrite (F' h ltac:(lia)) in E. discriminate.
   - rewrite (F r ltac:(lia)) in E'. discriminate. }
 subst r. fold l u in G,Y,P,W.
 pose proof (PipelineAdjacentCursor.packed _ _ _ _ _ _ _ _ _ (Z.to_nat l) L D ltac:(lia) P) as Z.
 fold u in Z. rewrite Z2Nat.id in Z by lia.
 rewrite Z in Y. split;[exists k,t,p;exact D|]. split;[exact (eq_sym Y)|].
 destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ h L ltac:(lia))) as [d S].
 assert (Q:l<NpcDeepJalIbAgePush.push u).
 { pose proof (NpcDeepJalIbAgeTail.count d u S) as A.
   unfold MatchFtqEdge.writes in W. apply andb_prop in W as [W _].
   unfold NpcDeepJalIbAgeCapacity.alloc in A. rewrite W in A.
   unfold NpcDeepJalIbAgePush.push in A|-*. destruct (flag u 108053);[|cbn in A;lia].
   rewrite <-Z. exact (strict _ (Z.to_nat l) 8%nat ltac:(lia) P). }
 split;[exact Q|]. intro B. split.
 - rewrite <-Y,Zminus_mod_idemp_l by lia.
   replace (tail u+l-1) with (tail u+(l-1)) by lia.
   exact (NpcDeepJalIbAgePush.written d u (l-1) S ltac:(lia)).
 - exact (PipelineFrontContiguous.prefix _ _ _ _ _ _ _ _ _ (Z.to_nat l) (Z.to_nat (l-1)) L D ltac:(lia) P ltac:(lia)).
Qed.
End PipelineAdjacentPredecessor.
