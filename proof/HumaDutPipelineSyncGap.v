From Coq Require Import ZArith Bool Lia.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Semantics.
From Huma Require Import HumaDutFrame HumaDutTrace HumaDutBus HumaDutFtqPcRead
 HumaDutPipelineTrapSimple HumaDutPipelineTrapRouting HumaDutPipelineTrapBackReduced
 HumaDutPipelineSeipTop HumaDutEpcStep HumaDutPipelineIllegalGap HumaDutSeip.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaNative.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
From Huma Require Import HumaDutPipelineIllegalCause.
Module PipelineSyncGap.
Import Frame Bus PipelineTrapSimple.
Section Trace.
Variables (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let tag:=word old 89888.
Definition routing_gap:=
 PipelineIllegalGap.gap env s j \/ ecall old \/ (tag=128 /\ mdeleg old) \/
 PipelineTrapRouting.vector s j mod 4<>0 \/
 (tag<>2048 /\ FtqPcRead.pc old mod 2<>0) \/
 (tag=2048 /\ FtqPcRead.pc old<>0) \/ PipelineSeipTop.changed (env j) old.
Definition routing_tail:=
 (tag<>128 -> ~mdeleg old) /\ PipelineTrapReduced.cause env s j /\
 (tag<>2048 -> PipelineIllegalGap.tval env s j).
Lemma breakpoint:tag=2048 -> (PipelineIllegalGap.tval env s j <-> FtqPcRead.pc old=0).
Proof.
 intro H. unfold PipelineIllegalGap.tval. fold old tag. rewrite H. reflexivity.
Qed.
Lemma split_routing:
 (~PipelineIllegalGap.gap env s j /\ PipelineIllegalGap.tail env s j) <-> ~routing_gap /\ routing_tail.
Proof.
 unfold PipelineIllegalGap.tail,routing_tail,routing_gap,EpcStep.even.
 rewrite PipelineTrapRouting.allowed,<-PipelineSeipTop.stable. fold old tag.
 split.
 - intros (I&[A D]&V&P&C&W&S). split.
   + intros [B|[B|[[_ B]|[B|[[K B]|[[K B]|B]]]]]].
     * exact (I B).
     * exact (A B).
     * exact (D B).
     * exact (B V).
     * exact (B (P K)).
     * exact (B (proj1 (breakpoint K) W)).
     * exact (S B).
   + exact (conj (fun _=>D) (conj C (fun _=>W))).
 - intros (No&D&C&W). split;[exact (fun B=>No (or_introl B))|].
   assert (A:~ecall old) by (intro B;apply No;right;left;exact B).
   assert (M:~mdeleg old).
   { intro B. refine (D _ B). intro K. apply No. right;right;left;auto. }
   split;[exact (conj A M)|].
   split.
   + destruct (Z.eq_dec (PipelineTrapRouting.vector s j mod 4) 0);[assumption|].
     exfalso. apply No. right;right;right;left;assumption.
   + split.
     * intro K. destruct (Z.eq_dec (FtqPcRead.pc old mod 2) 0);[assumption|].
       exfalso. apply No. right;right;right;right;left;auto.
     * split;[exact C|]. split.
       -- destruct (Z.eq_dec tag 2048) as [K|K];[|exact (W K)].
          apply (proj2 (breakpoint K)). destruct (Z.eq_dec (FtqPcRead.pc old) 0);[assumption|].
          exfalso. apply No. right;right;right;right;right;left;auto.
       -- intro B. apply No. right;right;right;right;right;right;exact B.
Qed.
Definition gap:=routing_gap \/ PipelineIllegalCause.gap env s j.
Definition tail:=(tag<>128 -> ~mdeleg old) /\ PipelineIllegalCause.cause_tail env s j /\
 (tag<>2048 -> PipelineIllegalGap.tval env s j).
Lemma split_fields:
 (~PipelineIllegalGap.gap env s j /\ PipelineIllegalGap.tail env s j) <-> ~gap /\ tail.
Proof.
 rewrite split_routing. unfold routing_tail,gap,tail.
 rewrite (PipelineIllegalCause.split_cause env s j). tauto.
Qed.
End Trace.
End PipelineSyncGap.
