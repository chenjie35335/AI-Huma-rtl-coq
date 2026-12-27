From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect.
Import Frame NativeStore Pack Select.
From Huma Require Import HumaDutBus HumaDutSlots.
Import Bus.
From Huma Require Import HumaDutLoadCore HumaDutLoadDecode.
From Huma Require Import HumaDutLoadAddress.
Import LoadLogic.
From Huma Require Import HumaDutResult HumaDutDest HumaDutCsrIrq HumaDutReadRoute.
Import Result.
From Huma Require Import HumaDutReclaim HumaDutEdgeRetire.
From Huma Require Import HumaDutRobFlags HumaDutPriority HumaDutIrqWindow HumaDutEdge
 HumaDutRobDoneBase.
Import Done.
From Huma Require Import HumaDutRobDoneWinner HumaDutRobDoneGrant HumaDutRobDoneHead
 HumaDutRobDoneCursor HumaDutRobDoneCapacity HumaDutInput HumaDutRetire HumaDutWbBase.
From Huma Require Import HumaDutRobDoneExecute HumaDutRobDoneIssueData HumaDutNpcNextPacket HumaDutRobDoneIssue
 HumaDutNpcNextHistory HumaDutNpcNextOrigin HumaDutNpcNextPort HumaDutNpcNextLife
 HumaDutNpcNextProducer HumaDutWbRobRetained HumaDutStqWrite HumaDutArbBus HumaDutCapture HumaDutMatchExtract.
From Huma Require Import HumaDutNpcDeepLaunch HumaDutNpcNextBru HumaDutNpcNextCond.
From Huma Require Import HumaDutReadZero HumaDutExAluWinner HumaDutPrfEdge HumaDutPc.
From Huma Require Import HumaDutNpcDeepGate HumaDutNpcDeepRelay HumaDutExMulMask.
From Huma Require Import HumaDutNpcDeepPacket.
From Huma Require Import HumaDutNpcDeepPartWinner HumaDutNpcDeepJointOther HumaDutNpcNextLowTable HumaDutNpcNextGates
 HumaDutNpcNextOther HumaDutWbRob HumaDutWbRobSelect HumaDutWbRobLanes HumaDutWbRobLoadRows HumaDutWbRobLoadFire
 HumaDutWbRobRest HumaDutWbRobEdge HumaDutNpcDeepJointIsolation HumaDutNpcNextPending.
From Huma Require Import HumaDutNpcDeepPartLoad HumaDutExLoadMux HumaDutExLoadPaths
 HumaDutSqNextSignals HumaDutSqNextMonitors HumaDutLdOwnerLive HumaDutLdOwnerRead HumaDutLdOwnerUnique
 HumaDutLdOwnerHistory HumaDutSqNextUpdate HumaDutSqNextAlloc HumaDutSqNextDispatch HumaDutNpcNextDispatch
 HumaDutNpcNextExpect HumaDutNpcDeepJointSilent.
From Huma Require Import HumaDutExLoadArray HumaDutLdOwnerUpdate HumaDutNpcDeepLifeWindow
 HumaDutMatchDecodeBus HumaDutSqNextGeneration HumaDutPipelineOrigin HumaDutNpcDeepLdOrigin
 HumaDutExLoadAgHistory HumaDutExLoadAgUpdate HumaDutExLoadAgSelect HumaDutExLoadAgFinal HumaDutExLoadAgPath.
From Huma Require Import HumaDutNpcDeepLdGate HumaDutNpcDeepLdState HumaDutNpcDeepLdWindow
 HumaDutNpcDeepLdFlush HumaDutNpcDeepLdEval HumaDutLdOwnerPins HumaDutStq HumaDutStqUpdate HumaDutNpcBankCheck HumaDutResultCheck.
From Huma Require Import HumaDutLdOwnerPaths HumaDutLdOwnerMux HumaDutLdOwnerEnable HumaDutLdOwnerWinner
 HumaDutLdOwnerMatrix HumaDutLdOwnerClass HumaDutLdOwnerMatrixRead HumaDutLdOwnerOrigin HumaDutLdOwnerShift
 HumaDutWbRobMask HumaDutStqFastTypeQBMatrix HumaDutStqFastTypeQBOr HumaDutStqFastTypeQBDispatch
 HumaDutWbRobEnqueue HumaDutRobDoneDispatch HumaDutNpcDeepLdCut.
Import Stq StqUpdate StqWrite LdOwnerPaths LdOwnerMux LdOwnerMatrix LdOwnerClass LdOwnerMatrixRead LdOwnerShift.
From Huma Require Import HumaDutSqNextWaveCert HumaDutSqNextCert HumaDutRobDoneEnqueue.
Module NpcDeepLdPosition.
Import LdOwnerEnable.
Definition expr q r:=let x:=slice (meta r) 20 14 6 in
 if q=?0 then VExprUniOp VUniNot x else VExprBinOp VBinEq x (RV.lit 6 q).
Definition eq_b f (p:pin) w a:=
 match f (pg p) (ix p) with
 | Some (RV.Eqn k v false None y) => (k =? id p) && (v =? w) && ResultCheck.same y (RV.resize w a)
 | _ => false end.
Fixpoint addressed f q (ps:list (branch*lane)) cs:=match ps,cs with
 | [],_=>true
 | (_,r)::tl,c::ct=>eq_b f c 1 (expr q r) && addressed f q tl ct
 | _,_=>false end.
Lemma checked : (let f:=cache in forallb (fun n=>addressed f (Z.of_nat n) (path (Z.of_nat n)) (nth n comparisons [])) (seq 0 64))=true.
Proof. vm_compute;reflexivity. Qed.
Lemma decode p e:eq_b cache p 1 e=true -> drives p 1 e.
Proof.
 unfold eq_b. rewrite cached. unfold drives.
 destruct (row_at cells _ _) as [[j u [] [a|] y]|];try discriminate.
 rewrite !andb_true_iff,!Z.eqb_eq. intros [[-> ->] X]. now rewrite (ResultCheck.sound _ _ X).
Qed.
Section Entry.
Variables d st:State.
Hypothesis H:observed d st.
Lemma equal q g r c:0<=q<64 -> valid r -> check cache (g,r) c=true ->
 eq_b cache c 1 (expr q r)=true -> flag_of st (gate g)=true ->
 grab st (meta r) 14 6=q.
Proof.
 intros Q [E [M _]] A B G.
 unfold check in A. apply andb_true_iff in A as [_ V].
 assert (X:drives (gate g) 1 (VExprBinOp VBinLAnd (ref (en r)) (ref c))).
 { unfold SqNextWaveCert.eqn in V. rewrite cached in V. unfold drives.
   destruct (row_at cells _ _) as [[j u [] [a|] y]|];try discriminate.
   rewrite !andb_true_iff,!Z.eqb_eq in V. destruct V as [[-> ->] D]. now rewrite (SqNextCert.sound _ _ D). } pose proof (decode _ _ B) as Y.
 pose proof (fragment _ _ H _ 20 14 6 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) M) as F.
 assert (C:PhysicalGuard.read d st (id c) (grab st (meta r) 14 6=?q)).
 { unfold expr in Y. cbv zeta in Y. destruct (q=?0) eqn:J.
   - apply Z.eqb_eq in J. subst q. apply (compute _ _ H _ _ _ _ _ _ Y).
     destruct F as [T U]. unfold ev,RV.resize,RV.cast. cbn [evalExpr sfbits]. unfold ev in U. rewrite U.
     set (x:=grab st (meta r) 14 6) in *. replace x with (Z.of_nat (Z.to_nat x)) by lia.
     assert (I:(Z.to_nat x<64)%nat) by lia. revert I. generalize (Z.to_nat x). intros n N.
     do 64 (destruct n;[reflexivity|]);lia.
   - exact (ExLoadAgSelect.equal _ _ H _ 6 _ _ _ _ Y F (conj Q eq_refl)). }
 pose proof (Stq.conjunction _ _ H _ _ _ _ _ X (StqWrite.flagbit _ _ H _ E) C) as D.
 unfold flag_of in G. rewrite (ReadRoute.bit_value _ _ _ _ D) in G. exact (proj1 (Z.eqb_eq _ _) (proj2 (andb_prop _ _ G))).
Qed.
Theorem slot q r:0<=q<64 -> winner st q=Some r -> grab st (meta r) 14 6=q.
Proof.
 intro B. pose proof LdOwnerEnable.verified as V. pose proof checked as A.
 cbv zeta in V,A. rewrite forallb_forall in V,A.
 specialize (V (Z.to_nat q) ltac:(apply in_seq;lia)). specialize (A (Z.to_nat q) ltac:(apply in_seq;lia)).
 rewrite Z2Nat.id in V,A by lia.
 pose proof (LdOwnerPaths.verified _ B) as T. unfold verify in T. cbv zeta in T.
 rewrite !andb_true_iff,Nat.eqb_eq in T.
 assert (W:Forall valid (map snd (path q))) by (rewrite inputs_checked by tauto;exact sources).
 unfold winner. revert V A W. generalize (path q),(nth (Z.to_nat q) comparisons []).
 induction l as [|[g s] tl IH];intros [|c ct] U R Y D;try discriminate.
 cbn [all_gates] in U. apply andb_true_iff in U as [X Z0].
 cbn [addressed] in R. apply andb_true_iff in R as [P J].
 inversion Y as [|? ? K M];subst.
 cbn [chosen] in D. destruct (flag_of st (gate g)) eqn:F;[|exact (IH _ Z0 J M D)].
 inversion D;subst. exact (equal _ _ _ _ B K X P F).
Qed.
End Entry.
End NpcDeepLdPosition.
