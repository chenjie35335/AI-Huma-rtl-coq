From Coq Require Import List ZArith Bool Lia.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaDutGuard.
From Huma Require Import HumaDutFrame HumaDutBus HumaDutPriority HumaDutEdge HumaDutGprOrigin
 HumaDutLdEnable HumaDutRobDonePhysical.
From coqutil.Z Require Import BitOps.
Import Frame Bus.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
From Huma Require Import HumaDutWbRobRetained HumaDutWbRobNonzero HumaDutLoadCore.
From Huma Require Import HumaDutCsrPathRowLaunch HumaDutStqFastTypeQBHeldSelectAlu
 HumaDutCsrPathRowIssue HumaDutStqFastTypeQBHeldOneIssue HumaDutGprIqLayout HumaDutRobDonePort.
From Huma Require Import HumaDutStqFastTypeQBHeldBefore HumaDutGprOriginMatch.
From Huma Require Import HumaDutGprOpSource HumaDutGprOpIqPacket HumaDutGprIqGrant
 HumaDutGprIqHistory HumaDutStatusBits HumaDutWbRobEnqueue HumaDutWbRobOwned HumaDutWbRobOrigin
 HumaDutGprOrigin HumaDutExAlu HumaDutExAluEnable HumaDutExAluDispatch0 HumaDutExAluDispatch1
 HumaDutExAluDispatch2 HumaDutExAluDispatch3 HumaDutExAluDispatch4 HumaDutExAluDispatch5
 HumaDutPrfEdge HumaDutStqWrite HumaDutBus HumaDutLdEnable HumaDutNpcDeepLifeWait.
Module NpcDeepLdIqAlu.
Import LoadLogic WbRobRetained StqFastTypeQBHeldOneIssue StqFastTypeQBHeldSelectAlu CsrPathRowIssue GprIqLayout.
Lemma fire_on st after l :
 PrfEdge.timing st after -> (l<6)%nat -> flag st (CsrPathRowLaunch.emit l)=true ->
 StatusBits.field (Bus.word st (arg l)) 0 5=1 -> flag st (fire l)=true.
Proof.
 intros T B E X. destruct l as [|[|[|[|[|[|l]]]]]];try lia.
 - exact (proj1 (ExAluEnable.pushed _ _ _ T ExAluDispatch0.connection (conj E X))).
 - exact (proj1 (ExAluEnable.pushed _ _ _ T ExAluDispatch1.connection (conj E X))).
 - exact (proj1 (ExAluEnable.pushed _ _ _ T ExAluDispatch2.connection (conj E X))).
 - exact (proj1 (ExAluEnable.pushed _ _ _ T ExAluDispatch3.connection (conj E X))).
 - exact (proj1 (ExAluEnable.pushed _ _ _ T ExAluDispatch4.connection (conj E X))).
 - exact (proj1 (ExAluEnable.pushed _ _ _ T ExAluDispatch5.connection (conj E X))).
Qed.
Theorem fired init env s k i t m p q l c :
 DutTrace.legal init env s (S k) ->
 Priority.event (env k) (env (S k)) (fst(s k)) i ->
 let n:=RobPhysical.index (fst(s k)) i in
 WbRobNonzero.allocated_lane s k n t m ->
 LdEnable.trap (fst(s k))=false ->
 let x:=GprOriginMatch.insn (GprOrigin.source s k i) in
 ExAlu.encoding x c -> bitSlice x 7 12<>0 ->
 (q<p<=k)%nat -> (S(S t)<=p)%nat -> emission s p n q l ->
 (forall r,(q<=r<p)%nat -> flag (fst(s r)) PhysicalGuard.running=true) ->
 (S(S t)<=q)%nat /\ flag (fst(s q)) (fire l)=true.
Proof.
 intros L E n A T x O NZ Q Birth (J&B&F&Y&Fr&U) P.
 pose proof (DutEdge.previous _ _ _ _ L) as K.
 pose proof (prefix _ _ _ _ q K ltac:(lia)) as D.
 destruct (CsrPathRowIssue.issued _ _ _ _ _ D (proj1 J) B F)
   as (a&b&[r [Z V]]&Route&M&Tag&Run).
 pose proof (proj1 (proj1 Z)) as R.
 assert (N:(n<128)%nat).
 { destruct (RobPhysical.event _ _ _ _ _ L E) as (I&H&_).
   exact (proj1 (RobPort.coordinates _ _ H I)). }
 destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ (S a) K ltac:(lia))) as [d H].
 assert (Y0:WbRobEnqueue.targets (fst(s(S a))) n b) by exact (conj M (eq_trans (eq_sym Tag) Y)).
 pose proof (proj1 (WbRobEnqueue.selected _ _ _ _ H N Y0)) as Insert.
 assert (A0:WbRobNonzero.allocated_lane s k n a b).
 { split;[split;[lia|split;[exact Insert|]]|exact Y0].
   specialize (Fr a r Z). rewrite Y,Nat2Z.id in Fr.
   intros v W. destruct (Nat.lt_ge_cases v q);[apply Fr;lia|].
   destruct (Nat.lt_ge_cases v p);[apply U;lia|]. apply (proj2 (proj2 (proj1 A))).
   lia. }
 destruct (WbRobNonzero.unique _ _ _ _ _ _ _ _ _ K A0 A) as [-> ->]. split;[exact R|].
 pose proof (GprOpSource.allocated _ _ _ _ _ _ _ _ L E A T O NZ) as Ctrl.
 assert (Bound:0<=WbRobOwned.rename s t m<2^7).
 { unfold WbRobOwned.rename,WbRobOrigin.tag,StqWrite.cut. exact (bitSlice_bounds 161 (161+7) _). }
 pose proof (GprIqHistory.arrived _ _ _ _ _ _ _ D
    (fun v W=>proj2 (proj2 (Run v W))) (GprIqGrant.select _ _ _ _ _ _ _ D Route)) as Arr.
 pose proof (proj1 (GprOpIqPacket.transfer _ _ _ _ _ _ H (proj1 M) Bound Ctrl Arr)) as Code.
 exact (fire_on _ _ _ (PrfEdge.running _ _ _ _ (prefix _ _ _ _ (S q) K ltac:(lia))
   (NpcDeepLifeWait.power _ _ _ _ D (StqFastTypeQBHeldBefore.power _ _ _ _ D (P q ltac:(lia))))) B F
   (eq_trans Code (proj1 Ctrl))).
Qed.
End NpcDeepLdIqAlu.
