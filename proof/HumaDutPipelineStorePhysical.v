From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus HumaDutSlots.
Import Frame Bus.
From Huma Require Import HumaDutPriority HumaDutEdgeRetire.

From Huma Require Import HumaDutLoadCore.
Import LoadLogic.

From Huma Require Import HumaDutLdClass.
From Huma Require Import HumaDutFaultFetch HumaDutLoadDecode HumaDutLoadFetch.
From Huma Require Import HumaDutFaultData HumaDutStqProtocol HumaDutLoadHistory.
From Huma Require Import HumaDutPtwNextInputs HumaDutWalkNext HumaDutIrqWinner HumaDutOrdinaryEntry
 HumaDutGprOrigin HumaDutGprOriginMatch HumaDutStqFastTypeQNoA.

From Huma Require Import HumaDutPtwDataPermit HumaDutPipelineFetchReport HumaDutPipelineStoreMasks
 HumaDutLdFault HumaDutStqStaMode HumaDutPtwNextInputs HumaDutWalkNext.
From Huma Require Import HumaDutPipelineDataReport HumaDutPipelineStoreReport
 HumaDutPipelineSv32Store HumaDutPtwDataFlags HumaDutPtwDataChild HumaDutPtwNextRefFault
 HumaDutStqStaReference HumaDutLoadAddress HumaWalkChecker.
Module PipelineStorePhysical.
Definition compose old i va :=
 let r:=bitSlice (WalkNext.data old i) 65 97 in
 let y:=bitSlice (WalkNext.data old i) 0 32 in
 if StqStaMode.direct old then va else
 if PtwRefFault.table r then parts (bitSlice y 10 30) (bitSlice va 0 12) 20 12
 else parts (bitSlice r 20 30) (bitSlice va 0 22) 10 22.
Lemma pick r y p sr :
 PtwDataPermit.pair r y p sr true=true ->
 (PtwRefFault.table r=true -> PtwDataFlags.leaf y false p sr true=true) /\
 (PtwRefFault.table r=false -> PtwDataFlags.leaf r true p sr true=true).
Proof.
 unfold PtwDataPermit.pair. destruct (PtwRefFault.table r) eqn:T;[|cbn;intuition discriminate].
 assert (A:PtwDataFlags.leaf r true p sr true=false).
 { unfold PtwRefFault.table,HumaWalkChecker.dut_descend in T.
   unfold PtwDataFlags.leaf. destruct (Z.testbit r 1),(Z.testbit r 3);
   rewrite ?andb_false_r in *;try discriminate;reflexivity. }
 rewrite A,orb_false_r. cbn [andb]. intuition discriminate.
Qed.
Section Report.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:Priority.event (env j) (env(S j)) old i.
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Hypothesis F:word old 89879=0.
Hypothesis I:IrqWinner.admits old.
Hypothesis K:StqProtocol.stores (LoadHistory.key x)=true.
Theorem address : PipelineStoreReport.safe env s j ->
 LoadAddress.address st=compose old i (StqStaReference.sum st).
Proof.
 intros [V [A W]]. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 pose proof (proj2 (EdgeRetire.active_iff _ _ _ _ L) E) as Act.
 unfold old,i in V. rewrite <- (PipelineFetchReport.selected _ _ _ _ L) in V.
 destruct (FaultFetch.clear d st H Act (proj2 (OrdinaryEntry.quiet _ _ _ _ L E F I)) V) as [B _].
 assert (S0:LoadDecode.store st=true).
 { unfold LoadDecode.store,hit. rewrite LoadHistory.canonical.
   pose proof (LoadFetch.fetch _ _ _ _ L Act) as Y. fold st i in Y. rewrite B in Y.
   rewrite Y. unfold st,i. rewrite (PipelineStoreMasks.raw _ _ _ _ L E N). exact K. }
 assert (M:LdClass.memory st) by (right;exact S0).
 pose proof (proj2 (FaultData.alignment _ _ H Act B M) A) as Z.
 destruct (LdFault.data d st H M Act B) as (_ & _ & _ & _ & OK).
 change (flag st 213849=false) in Z. rewrite OK,negb_false_iff in Z.
 pose proof (StqStaMode.synced _ _ _ _ L) as T. change (flag st 99402=flag st 212721 && negb (StqStaMode.direct old)) in T.
 rewrite Z in T.
 pose proof (PtwInputs.selected _ _ _ _ false L) as X.
 change (word st 104268=bitSlice (WalkNext.data old i) 65 97) in X.
 pose proof (StqStaReference.effective d st H Act B S0) as Y.
 destruct (PtwDataFlags.level_true d st H Act) as [R D].
 pose proof (PtwDataFlags.level_false d st H Act) as U.
 destruct (PipelineDataReport.mode _ _ _ _ L) as [G J]. fold st old in G,J.
 unfold LoadAddress.address,LoadAddress.translated,LoadAddress.page4k,LoadAddress.upper_leaf,
   LoadAddress.mega,compose. cbv zeta. change (flag st 99402=true && negb (StqStaMode.direct old)) in T. rewrite T,Y. cbn [andb].
 unfold PipelineSv32Store.permit in W. fold old i in W.
 destruct (StqStaMode.direct old);[reflexivity|].
 destruct (pick _ _ _ _ W) as [C M0].
 pose proof (PtwDataChild.selected _ _ _ _ L) as X0. fold st old i in X0.
 unfold LoadDecode.writing in R,U. rewrite B,S0,G,J,X in R. rewrite B,S0,G,J,X0 in U.
 rewrite D,U,R,X0,X. cbn [andb].
 destruct (PtwRefFault.table (bitSlice (WalkNext.data old i) 65 97)) eqn:Z1.
 - rewrite (C eq_refl). reflexivity.
 - rewrite (M0 eq_refl). reflexivity.
Qed.
End Report.
End PipelineStorePhysical.
