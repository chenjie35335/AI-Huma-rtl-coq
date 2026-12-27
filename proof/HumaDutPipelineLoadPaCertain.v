From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutBus.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge.

Import Bus.

From Huma Require Import HumaDutPipelineL1Unique HumaDutPipelineLoadPaMode HumaDutNpcDeepLdIqLsuTlMux.

From Huma Require Import HumaDutPipelineLoadPaSource HumaDutPipelineLoadPaAccept
 HumaDutPipelineLoadPaVa HumaDutPipelineLoadPaRead HumaDutPipelineLoadPaForward HumaDutInput
 HumaDutWbRobRetained HumaDutPipelineAgUnique HumaDutNpcDeepLdIqRpUnique HumaDutStqFastTypeQPlain
 HumaDutExLoadAgHistory HumaDutLdOwnerHistory.
From Huma Require Import HumaNative.
From Huma Require Import HumaDutPipelineLoadPaCached HumaDutPipelineLoadPaDecide HumaDutPipelineLoadPaTransit HumaDutPipelineLoadPaHistory HumaDutNpcDeepLdIqLsuFault HumaDutNpcDeepLdResponse HumaDutExLoadMux HumaDutPipelineLoadPaStep HumaDutLdOwnerRead.
Module PipelineLoadPaCertain.
Import PipelineL1Unique PipelineLoadPaForward PipelineLoadPaHistory NpcDeepLdIqLsuFault.
Theorem translated init env s k q n a :
 DutTrace.legal init env s (S k) -> StqFastTypeQPlain.no_atomic s (S k) -> 0<=q<64 ->
 ExLoadAgHistory.paired s k q n a ->
 NpcDeepLdResponse.returning (fst(s k)) q=true ->
 failed (fst(s k)) q=false ->
 word (fst(s k)) (LdOwnerRead.ff q 8)=1 /\ exists p,PipelineLoadPaHistory.last s q a k p.
Proof.
 intros L N B Pa Ret PF.
 pose proof (DutEdge.previous _ _ _ _ L) as Lk.
 destruct (PipelineLoadPaHistory.history _ _ _ _ _ _ _ Lk B Pa) as [[Zero Ab]|(p&La&Eq)].
 2:{ split;[|eauto]. destruct k as [|k];[destruct La as [[_ R] _];lia|].
     pose proof (PipelineLoadPaStep.raw _ _ _ _ _ Lk B) as U.
     cbv zeta in U. rewrite <- (stable _ _ _ _ _ Lk B),Eq in U. exact (f_equal (@fst Z Z) U). }
 exfalso. destruct (PipelineLoadPaTransit.point _ _ _ _ _ _ _ L N B Pa Ret) as ([|p]&T&_&D);[lia|].
 destruct Pa as [Alloc [NA [AK [AC No]]]].
 pose proof (WbRobRetained.prefix _ _ _ _ (S p) Lk ltac:(lia)) as Lp.
 pose proof (DutEdge.previous _ _ _ _ Lp) as P.
 assert (NP:StqFastTypeQPlain.no_atomic s (S p)) by (intros b u U;apply N;lia).
 apply LdOwnerHistory.most_recent in Alloc as [_ [F J]].
 destruct (PipelineLoadPaDecide.decision _ _ _ _ _ Lp NP ltac:(lia) B D) as [Hit|[Fault|(i&I&Ix&V&Ask)]].
 - rewrite (Ab p ltac:(lia)) in Hit. discriminate.
 - assert (prop:forall r,(p<r<=k)%nat -> failed (fst(s r)) q=false -> False).
   { clear PF. induction r as [|r IH];[lia|]. intros R G.
     destruct (step _ _ _ _ _ (WbRobRetained.prefix _ _ _ _ (S r) Lk ltac:(lia)) B (J r ltac:(lia)) G) as [G1 G2].
     destruct (Nat.eq_dec p r) as [->|Ne];[rewrite Fault in G2;discriminate|apply IH;auto;lia]. }
   exact (prop k ltac:(lia) PF).
 - destruct (ExLoadMux.frame _ _ _ _ P) as (d&H&R).
   destruct (PipelineLoadPaCached.skipped _ _ i q H R B I Ix V Ask) as (u&U&Y&M&Valid).
   destruct (rp _ u U Y) as [A D0].
   assert (Gt:(a<p)%nat).
   { destruct (Nat.eq_dec a p);[|lia]. subst p.
     destruct (source_of _ _ H _ B AC) as (l&G&Z&S&Acc). exfalso.
     apply (NpcDeepLdIqRpUnique.cross _ _ _ _ Lp NP ltac:(lia) l (u-4)%nat G ltac:(lia) Z A).
     exact (eq_trans S (eq_trans M D0)). }
   assert (Pa:ExLoadAgHistory.paired s p q n a).
   { split;[apply LdOwnerHistory.most_recent;repeat split;try lia;try assumption;intros;apply J;lia|].
     split;[exact NA|]. split;[exact Gt|]. split;[exact AC|]. intros;apply No;lia. }
   destruct (PipelineLoadPaHistory.history _ _ _ _ _ _ _ P B Pa) as [[Bad _]|(r&[Range [HH _]]&_)].
   + unfold PipelineLoadPaStep.result in Bad. rewrite Valid in Bad. discriminate.
   + rewrite (Ab r ltac:(lia)) in HH. discriminate.
Qed.
End PipelineLoadPaCertain.
