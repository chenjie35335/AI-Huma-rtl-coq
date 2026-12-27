From Coq Require Import ZArith Bool Lia.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From Huma Require Import HumaDutTrace HumaDutFrame HumaDutBus HumaDutLoadCore HumaDutSlots
 HumaDutPriority HumaDutEdge HumaDutFrontRetired HumaDutFrontTranslation HumaDutCsrPathExact
 HumaDutStqFastTypeQNoA HumaDutPipelineBranch HumaDutMatchReplay HumaDutNpcDeepRecord
 HumaDutNpcDeepRelay HumaDutSeqCompare HumaDutChecker HumaDutCsrEvent.
From coqutil.Z Require Import BitOps.
Import Frame Bus LoadLogic.
Local Open Scope Z_scope.
From HumaDut Require Import HumaCircuit HumaRTLIL.

#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
From Huma Require Import HumaDutOrdinaryEntry.

From Huma Require Import HumaDutAddMove HumaDutPipelineFlow HumaDutPipelineWidth
 HumaDutPipelineBranchOwner HumaDutPipelineBranchSample HumaDutPipelineBranchPorts
 HumaDutPipelineSourceValue HumaDutPipelineOperandReference HumaDutPipelineRegisterReference
 HumaDutStqFastTypeRetire HumaDutGprPositive HumaDutStqDataVersion HumaDutLoadDecode HumaDutNpcFetch
 HumaDutEdgeRetire.
From Huma Require Import HumaDutPipelineWakeSource HumaDutWbRobNonzero HumaDutRobDonePhysical HumaDutNpcDeepIqHistory.
From Huma Require Import HumaDutNpcDeepLdIqNetworks HumaDutNpcDeepDecision HumaDutPipelineSymmetry.
From Huma Require Import HumaDutLoadHistory HumaDutPipelineBranchRoute HumaDutPc HumaDutWbRobRetained.
Module PipelineBranchUnsigned.
Definition fixed x:=bitSlice x 20 25=0 /\ (LoadHistory.funct3 x=6 \/ LoadHistory.funct3 x=7).
Lemma decide x:fixed x \/ ~fixed x.
Proof.
 unfold fixed. destruct (Z.eq_dec (bitSlice x 20 25) 0),
   (Z.eq_dec (LoadHistory.funct3 x) 6),(Z.eq_dec (LoadHistory.funct3 x) 7);tauto.
Qed.
Lemma zero f a:(f=6 \/ f=7) -> 0<=a -> NpcDeepDecision.test f a 0=false.
Proof.
 intros [->| ->] H;change ((a<?0)=false);apply Z.ltb_ge;exact H.
Qed.
Section Control.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env (S j)).
Let x:=MatchReplay.dispatched s j i.
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:Priority.event (env j) (env (S j)) old i.
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Hypothesis C:OrdinaryEntry.clear old st.
Hypothesis S0:PipelineBranch.supported x.
Theorem route:x mod 128=99 -> fixed x -> PipelineFlow.route env s j i.
Proof.
 intros Br [Z0 U]. refine (conj N (conj C (conj S0 _))). intros _ k l O _ _.
 destruct (PipelineFlow.entry _ _ _ _ L E C) as [T _].
 destruct (PipelineBranch.classify _ _ _ _ L E N T (proj1 S0)) as [_ Ctrl].
 pose proof (NpcDeepRecord.positive _ _ _ _ _ _ _ L E Ctrl O) as B.
 destruct (PipelineBranchOwner.origin _ _ _ _ _ _ L E N T (proj1 S0) O)
   as (t&m&A&Path&Run&Z&X&Y). fold i x in X,Y,Z.
 pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as I.
 pose proof (GprPositive.no_fault _ _ _ _ _ (DutEdge.previous _ _ _ _ L) I
   (StqFastTypeRetire.clean _ _ _ _ _ L I E T)) as F.
 fold i in F. rewrite Z in F.
 assert (Port:forall b:bool,
   let a:=snd (PipelineRegisterReference.version old j i x b) in
   PipelineBranchPorts.value (fst(s k)) l b=
    (if a=?0 then 0 else NpcDeepLdIqNetworks.read (fst(s k)) a)).
 { intro b. unfold old. rewrite X in Br,Y |- *.
   exact (proj2 (PipelineBranchSample.physical init env s j i t m k l b L E N A Path ltac:(lia) Run F Y (or_introl Br))). }
 assert (Zero:PipelineRegisterReference.version old j i x true=(j,0)).
 { unfold PipelineRegisterReference.version,StqDataVersion.rs2. rewrite Z0. reflexivity. }
 pose proof (Port true) as D. fold old in D. rewrite Zero in D.
 change (NpcDeepRelay.y (fst(s k)) l=0) in D.
 pose proof (PipelineBranchRoute.reference _ _ _ _ L E N C S0 true (or_introl Br)) as R.
 fold old i x st in R. rewrite Zero in R. change (SeqCompare.b st=0) in R.
 split;[|intro Jump;fold i x in Jump;congruence]. intros _. cbv zeta. fold st i x.
 rewrite D,R. rewrite !zero by
   (first [exact U |
     destruct (Frame.at_edge _ _ _ _ L) as [d H];exact (proj1 (proj1 (PhysicalPc.get d st H 215200 32 826 228 ltac:(vm_compute;auto)))) |
     destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ k L ltac:(lia))) as [d H];
     destruct l;[exact (proj1 (proj1 (PhysicalPc.get d _ H 332099 32 650 806 ltac:(vm_compute;auto))))|
                 exact (proj1 (proj1 (PhysicalPc.get d _ H 332184 32 650 805 ltac:(vm_compute;auto))))]]).
 reflexivity.
Qed.
End Control.
End PipelineBranchUnsigned.
