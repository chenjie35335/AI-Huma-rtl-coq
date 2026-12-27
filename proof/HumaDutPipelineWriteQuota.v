From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.

Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge.
From Huma Require Import HumaDutLoadCore.
Import LoadLogic.

From Huma Require Import HumaDutWbRobRetained.

From Huma Require Import HumaDutPipelineRetryEntry.

From Huma Require Import HumaDutStq.

From Huma Require Import HumaDutPipelineRetryEntry.

Import PipelineRetryEntry.

From Huma Require Import HumaDutPipelineWriteVolume.
Import PipelineWriteVolume.

From Huma Require Import HumaDutPipelineWriteRun.
From Huma Require Import HumaDutPipelineWriteBacklog.
Import PipelineWriteRun PipelineWriteBacklog.
From Huma Require Import HumaDutPipelineWriteBlocks HumaDutPipelineWriteStep
 HumaDutPipelineWriteRoute.
Import PipelineWriteRoute PipelineWriteBlocks.

Module PipelineWriteQuota.
Definition traffic (s:nat->IFF) j:=flag (fst(s j)) 177400=true /\
 (probe (fst(s j)) \/ walker (fst(s j))).
Definition rival s u j i:=(j+14<=u+i+tally s (S u) (j-u-1))%nat /\
 forall n,((i-14)*n<=j-u-1)%nat ->
 exists b,(u<b /\ b+n<=j)%nat /\ delayed s b n.
Definition slot s u j i:=blocked_fill s j i \/
 (i=17%nat /\ (traffic s j \/ traffic s (Nat.pred j))) \/ rival s u j i.
Lemma lower init env s u j i l:DutTrace.legal init env s j ->
 (u<j /\ 14<=l<i /\ i<18)%nat -> PipelineWriteStep.held s u j ->
 pending (fst(s j)) l=true -> rival s u j i.
Proof.
 intros L J H V.
 destruct (PipelineWriteStep.count _ _ _ u _ l L ltac:(lia) ltac:(lia)
   ltac:(intros b B c m C;apply H;lia) V) as (xs&D&R&Y).
 assert (W:(List.length xs<=tally s (S u) (j-u-1))%nat).
 { apply NoDup_incl_length;[exact D|]. intros x X.
   destruct (Y x X) as (B&z&M&[(_&A&E&_)|[T _]]);[|lia].
   apply filter_In. split;[apply in_seq;lia|unfold high;rewrite A,E;reflexivity]. }
 split;[lia|]. intros n M.
 destruct (streak s (S u) (j-u-1)%nat (i-14)%nat n ltac:(lia)) as (b&B&O).
 exists b. split;[lia|]. exact (consequence _ _ _ _ b n L ltac:(lia) O).
Qed.
Lemma each init env s u j i:DutTrace.legal init env s (S j) ->
 (u<j /\ 14<=i<18)%nat -> PipelineWriteStep.held s u j ->
 pending (fst(s(S j))) i=true -> slot s u j i.
Proof.
 intros L J H V.
 destruct (PipelineWriteStep.edge _ _ _ _ u i L ltac:(lia) ltac:(lia) H V) as (l&O&P&[A|[A|[E A]]]).
 - right;right. exact (lower _ _ _ u _ i l (DutEdge.previous _ _ _ _ L) ltac:(lia) H P).
 - left. exists i;split;[lia|exact A].
 - assert (X:forall b,(b<=j)%nat -> flag (fst(s b)) 177400=true -> traffic s b).
   { intros b B W. destruct (Stq.on_trace _ _ _ _ (WbRobRetained.prefix _ _ _ _ b L ltac:(lia))) as (d&D&U).
     exact (conj W (outcome _ _ D U W)). }
   right;left. split;[exact E|]. destruct A as [A|A];[left|right];apply X;[lia|exact A|lia|exact A].
Qed.
End PipelineWriteQuota.
