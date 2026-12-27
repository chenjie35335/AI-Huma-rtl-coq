From Huma Require Import HumaDutResultCheck.
From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
Import ReadZero.

From Huma Require Import HumaNative HumaDutBus HumaDutPack HumaDutLdOwnerPins HumaDutExLoadAgPins
 HumaDutExLoadArray.
Import ReadZero Bus Pack LdOwnerPins ExLoadAgPins.
Local Opaque ExLoadAgPins.route LdOwnerPins.route ExLoadArray.base.
From Huma Require Import HumaDutNpcDeepLdWires HumaDutNpcDeepLdEval HumaDutNpcBankCheck.

From Huma Require Import HumaDutPc.
From Huma Require Import HumaDutExLoadBank HumaDutReadBank HumaDutNpcDeepLdIqLsuResult.

From Huma Require Import HumaDutNpcDeepLdIqLsuDataPins HumaDutNpcDeepLdIqLsuDataGate HumaDutExLoadMux.
From Huma Require Import HumaDutNpcDeepLdIqLsuBank HumaDutNpcDeepLdEligible HumaDutPipelineLoadWordMux
 HumaDutGuard HumaDutLoadCore HumaDutNpcDeepLdKeep HumaDutLdOwnerRead.
From Huma Require Import HumaDutNpcDeepLdResponse HumaDutNpcDeepLdMask HumaDutNpcDeepLdWrite
 HumaDutNpcDeepLdIqLsuClean HumaDutPipelineLoadChannel HumaDutExLoadQueue
 HumaDutTrace HumaDutWbRobRetained HumaDutExLoadAgIssue HumaDutExLoadLast.
From Huma Require Import HumaDutNpcDeepLdIqS2Record HumaDutInput HumaDutRetire HumaDutMatchDecodeBus
 HumaDutExLoadResponse HumaDutReadRoute HumaDutPipelineLoadDevicePort HumaDutNpcDeepLdWindow HumaDutNpcDeepLdState.
From Huma Require Import HumaDutEdge HumaNative HumaDutSelect. 
Import LoadLogic ExLoadMux NpcDeepLdEval NpcBankCheck Select.
From Huma Require Import HumaDutMatchFtqLogic HumaDutStore.
Import NativeStore MatchFtqBus.
From Huma Require Import HumaDutPipelineLoadHeldMmLlcMux HumaDutPipelineLoadHeldMmLlcChoice HumaDutPipelineLoadHeldMmLlcEntry.
Module PipelineLoadHeldMmLlcCompletion.
Import PipelineLoadHeldMmLlcMux PipelineLoadHeldMmLlcChoice.
Lemma exclusive d st i a (H:observed d st) (I:(i<8)%nat) (S0:sel st (Z.of_nat i)=true):
 mux st a=word st (a+16*Z.of_nat i).
Proof.
 pose proof (proj2 (choice d st H i I S0)) as F.
 unfold mux,item. rewrite (F 0 ltac:(lia)).
 rewrite (F 1 ltac:(lia)).
 rewrite (F 2 ltac:(lia)).
 rewrite (F 3 ltac:(lia)).
 rewrite (F 4 ltac:(lia)).
 rewrite (F 5 ltac:(lia)).
 rewrite (F 6 ltac:(lia)).
 rewrite (F 7 ltac:(lia)).
 destruct i as [|[|[|[|[|[|[|[|i]]]]]]]];try lia;
 cbn [Z.of_nat Pos.of_succ_nat Z.eqb Pos.eqb];rewrite ?Z.lor_0_r,?Z.lor_0_l;reflexivity.
Qed.
Lemma origin init env s k (L:DutTrace.legal init env s k) (P:(0<k)%nat):
 let st:=fst(s k) in flag st 195886=true -> exists t,(0<t<k)%nat /\ flag (fst(s t)) 268690=true /\
 word (fst(s t)) 268688=3 /\ word st 197711=word (fst(s t)) 268685.
Proof.
 intros st A. destruct (Frame.at_edge _ _ _ _ L) as [d H]. fold st in H.
 pose proof (selected _ _ H A) as B. rewrite (master _ _ H) in B.
 assert (J:exists i,(i<8)%nat /\ sel st (Z.of_nat i)=true).
 { unfold mux,item in B.
   destruct (sel st 0) eqn:S0;[exists 0%nat;split;[lia|exact S0]|].
   destruct (sel st 1) eqn:S1;[exists 1%nat;split;[lia|exact S1]|].
   destruct (sel st 2) eqn:S2;[exists 2%nat;split;[lia|exact S2]|].
   destruct (sel st 3) eqn:S3;[exists 3%nat;split;[lia|exact S3]|].
   destruct (sel st 4) eqn:S4;[exists 4%nat;split;[lia|exact S4]|].
   destruct (sel st 5) eqn:S5;[exists 5%nat;split;[lia|exact S5]|].
   destruct (sel st 6) eqn:S6;[exists 6%nat;split;[lia|exact S6]|].
   destruct (sel st 7) eqn:S7;[exists 7%nat;split;[lia|exact S7]|].
   discriminate B. }
 destruct J as (i&I&T).
 rewrite (exclusive d st i _ H I T) in B.
 rewrite (tag _ _ H),(exclusive d st i _ H I T).
 destruct (PipelineLoadHeldMmLlcEntry.origin _ _ _ _ i L P I (proj1 (choice d st H i I T)))
  as (t&U&V&W&X). exists t. split;[exact U|]. split;[exact V|]. split;[rewrite <-W;exact B|exact X].
Qed.
End PipelineLoadHeldMmLlcCompletion.
