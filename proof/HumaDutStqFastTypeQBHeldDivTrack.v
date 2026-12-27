From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect HumaDutBus
  HumaDutInput HumaDutSlots HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2
  HumaDutSlotsBank3 HumaDutSlotsBank4 HumaDutRetire HumaDutWbBase.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge HumaDutReadZero HumaDutPrfBank HumaDutPrfPort HumaDutDest.
From Huma Require Import HumaDutPrf HumaDutReadBank HumaDutEdgeRetire HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutPrfEdge HumaDutPrfUpdate HumaDutPrfHistory HumaDutPrfWriter HumaDutReadRoute.
Import PrfEdge.
From Huma Require Import HumaDutArb.
Import Arb.
From Huma Require Import HumaDutArbSources HumaDutArbLatch HumaDutArbKill HumaDutArbVectors HumaDutArbBus.
Import ArbSources.
From Huma Require Import HumaDutArbIssue HumaDutArbProducer HumaDutUValue.
From Huma Require Import HumaDutArbExec HumaDutArbInteger.
From Huma Require Import HumaDutExAlu HumaDutExMulProducer HumaDutExMulRetire
 HumaDutStatusBits HumaDutArbHistory HumaDutGprData HumaDutFetchLine HumaDutCsrEvent.
From Huma Require Import HumaDutExAluEnable HumaDutExAluIssue HumaDutExAluGpr HumaDutExMulPermit
 HumaDutExMulDispatch HumaDutExMulIssue HumaDutExMulMask HumaDutExAluPath3 HumaDutExAluExecute3.
From Huma Require Import HumaDutExAluDispatch0 HumaDutExAluDispatch1 HumaDutExAluDispatch2 HumaDutExAluDispatch3
 HumaDutExMulWinner HumaDutExMulResult HumaDutExMulCapture HumaDutCapture HumaDutStqWrite HumaDutArbKill HumaDutCsrIrq HumaDutExDiv HumaDutExDivWin HumaDutExMul .
From Huma Require Import HumaDutExAluDispatch4 HumaDutExAluDispatch5 HumaDutStqFastTypeQBHeldFeedback HumaDutStqFastTypeQBHeldFirst HumaDutStqFastTypeQBHeldClass HumaDutStqFastTypeQBHeldSlice HumaDutCsrPathRowIssue HumaDutCsrPathRowLaunch HumaDutGprIqLayout HumaDutStqDataReg HumaDutStqFastTypeQBHeldDest HumaDutWbRob HumaDutWbRobPacket HumaDutWbRobRetained.

From Huma Require Import HumaDivControl HumaDutExDivTag HumaDutExDivBus HumaDutExDivSign HumaDutExDivTrace
 HumaDutStqFastTypeQBHeldDiv HumaDutExDivLoad HumaDutStqFastTypeQBHeldOneIssue HumaDutWbRobCommit.
Module StqFastTypeQBHeldDivTrack.
Import ExDiv ExDivSign ExDivTag ExDivBus WbRobRetained.
Section Divide.
Variables c:ExDiv.lane.
Variables p:ExDivSign.path.
Variable k:ExDivTag.tags.
Hypothesis C:checks c.
Hypothesis V:ExDivTag.valid c p k.
Lemma edge init env s j :
 DutTrace.legal init env s (S j) -> let st:=fst(s j) in let after:=fst(s(S j)) in
 sel after (busy c)=true ->
 (0<j)%nat /\ flag st PhysicalGuard.running=true /\
 ((sel st (en c)=true /\ word after (id (rob p))=word st (id (arg (index k))) /\
    word after (id (dest p))=word st (id (arg (dest_reg k)))) \/
  (sel st (busy c)=true /\ word after (id (rob p))=word st (id (rob p)) /\
    word after (id (dest p))=word st (id (dest p)))).
Proof.
 intros L st after B.
 destruct (ExDivTrace.timing _ _ _ _ L) as (d&H&U&R&Y).
 destruct (control _ _ H c _ _ StqFastTypeQBHeldDiv.dummy (DC.load StqFastTypeQBHeldDiv.dummy)
   (0,0) C U Y) as [_ [F [_ [Q _]]]].
 unfold ExDivTrace.st in *. fold st after in H,U,R,Y,F,Q.
 unfold sel in B. rewrite Q in B. apply andb_true_iff in B as [J D].
 pose proof (DutEdge.previous _ _ _ _ L) as L0.
 destruct (StqFastTypeQBHeldFirst.cases _ _ _ _ L0) as [[_ A]|[N A]].
 { unfold ExDivTrace.rst,flag,word in J. rewrite A in J. discriminate. }
 split;[exact N|]. split;[exact (WbRobCommit.running _ _ _ _ L0 A)|].
 rewrite J in Y. destruct V as (T&M&K&_).
 pose proof (ExDivTag.capture _ _ _ H U R Y _ _ _ _ T M ltac:(lia)) as X.
 pose proof (ExDivTag.capture _ _ _ H U R Y _ _ _ _ T K ltac:(lia)) as Z.
 unfold sel in X,Z. unfold DC.busy_d in D. rewrite <-F in D.
 destruct (flag st (id (accept c))) eqn:P.
 - left. split;[|auto]. unfold DC.accept in F. symmetry in F.
   exact (proj1 (proj1 (andb_true_iff _ _) F)).
 - right. split;[|auto]. cbn [orb] in D. unfold DC.live in D.
   exact (proj1 (proj1 (andb_true_iff _ _) (proj1 (proj1 (andb_true_iff _ _) D)))).
Qed.
Lemma held init env s j :
 DutTrace.legal init env s j -> (0<j)%nat -> sel (fst(s j)) (busy c)=true ->
 exists q,(0<q<j)%nat /\ sel (fst(s q)) (en c)=true /\
 word (fst(s j)) (id (rob p))=word (fst(s q)) (id (arg (index k))) /\
 word (fst(s j)) (id (dest p))=word (fst(s q)) (id (arg (dest_reg k))) /\
 (forall x,(q<=x<j)%nat -> flag (fst(s x)) PhysicalGuard.running=true).
Proof.
 induction j as [|j IH];intros L J B;[lia|].
 destruct (edge _ _ _ _ L B) as (A&R&[(E&X&Y)|(E&X&Y)]).
 - exists j. split;[lia|]. split;[exact E|]. rewrite X,Y. repeat split.
   intros x O0. replace x with j by lia;exact R.
 - destruct (IH (DutEdge.previous _ _ _ _ L) A E) as (q&Q&G&S&D&U).
   exists q. split;[lia|]. rewrite X,Y. split;[exact G|]. split;[exact S|]. split;[exact D|].
   intros x H. destruct (Nat.eq_dec x j) as [->|N];[exact R|apply U;lia].
Qed.
End Divide.
End StqFastTypeQBHeldDivTrack.
