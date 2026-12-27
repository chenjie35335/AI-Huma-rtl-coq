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
From Huma Require Import HumaDutLoadCore HumaDutInput HumaDutEdge HumaDutCapture
  HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2 HumaDutSlotsBank3
  HumaDutSlotsBank4 HumaDutCapture2 HumaStore.
Import Capture.
From Huma Require Import HumaDutStq HumaDutStqLanes HumaDutStqPack HumaDutStqArray.
Import Stq StqPack StqArray.
From Huma Require Import HumaDutStqRead HumaDutStqPorts0 HumaDutStqPorts1.
From Huma Require Import HumaDutStqTrace HumaDutStqUpdate HumaDutStqWrite LatestVisibleWrite.
From Huma Require Import HumaDutStqHistory HumaDutStoreBus HumaDutStoreDecode
 HumaDutStoreDecodeData HumaDutLoadAddress.
From Huma Require Import HumaDutStqCommit HumaDutStqGates0 HumaDutStqGates1
  HumaDutStqEffects HumaDutLoadHistory HumaDutLoadFetch HumaDutLoadDecode
  HumaDutNpc HumaDutNpcRob HumaDutEdgeRetire.
Import StqTrace StqCommit StqHistory StqWrite.
From Huma Require Import HumaDutStqProtocol HumaDutReadRoute.
Import StqProtocol LoadLogic.
From Huma Require Import HumaDutSqWbd HumaDutSqCursor.
Import SqWbd SqCursor.
From Huma Require Import HumaDutSqGates.
Import SqGates.
From Huma Require Import HumaDutSqPrefix HumaDutCsrIrq HumaDutLdEnable HumaDutRobFlags.
From Huma Require Import HumaDutSqFlush HumaDutUpstream.
From Huma Require Import HumaDutDest HumaDutReclaim.
Import StqUpdate.
From Huma Require Import HumaDutSqNextEntries.
Import SqNextEntries.
From Huma Require Import HumaDutSqNextCert HumaDutSqNextAlloc.
Import SqNextCert SqNextAlloc.
From Huma Require Import HumaDutSqNextValid HumaDutSqNextFields HumaDutRetire.
Import SqNextValid.
From Huma Require Import HumaDutSqNormal HumaDutNoWrite HumaDutLdStep HumaDutRdStep HumaDutChecker
  HumaDutRead HumaDutReadLanes HumaDutReadZero HumaDutRetire HumaDutFetchLine HumaDutLdTrace HumaDutCapture0.
From Huma Require Import HumaDutMemStep HumaDutStqDataHistory HumaDutStqDataBridge.
From Huma Require Import HumaDutStqDataMem HumaDutSqNextPermit.
From Huma Require Import HumaDutSqNextMem HumaDutStqDataIssue HumaDutStqDataExecute.
From Huma Require Import HumaDutStqDataFinal.
From Huma Require Import HumaDutSqNextUpdate HumaDutSqNextDispatch HumaDutPriority HumaDutRobDonePhysical.
Import SqNextUpdate SqNextDispatch.
From Huma Require Import HumaDutSqNextReplay HumaDutSqNextWaveCert HumaDutSqNextWaves
 HumaDutSqNextMonitors HumaDutSqNextSignals HumaDutSqNextCollision.
From Huma Require Import HumaDutSqNextGeneration.
Import SqNextGeneration SqNextSignals.
From Huma Require Import HumaDutExLoadMux HumaDutExLoadArray HumaDutExLoadMeta
 HumaDutExLoadObserver HumaDutExLoadPort HumaDutExLoadQueue HumaDutExLoadResponse
 HumaDutExLoadFinal HumaDutReadZero HumaDutPc.
Import SqNextSensors SqNextSignals.
From Huma Require Import HumaDutLdOwnerRead.
Import LdOwnerRead.
From Huma Require Import HumaDutLdOwnerPins.
Import LdOwnerPins.
From Huma Require Import HumaDutLdOwnerPaths HumaDutLdOwnerHistory HumaDutLdOwnerUpdate HumaDutStqDataReg.
Import LdOwnerPaths LdOwnerHistory LdOwnerUpdate.
From Huma Require Import HumaDutMatchPath.
From Huma Require Import HumaDutLdOwnerMux.
Import LdOwnerMux.
Module LdOwnerWinner.
Lemma driver p xs : firing table p xs = true -> drives p 1 (VExprUniOp VUniOr (merged_expr xs)).
Proof.
 unfold firing,drives. rewrite cached. destruct (row_at cells _ _) as [[k w b a e]|];[|discriminate].
 destruct b,a;try discriminate.
 repeat match goal with
 | |- context [match ?x with _ => _ end] => destruct x;try discriminate
 end.
 rewrite !andb_true_iff,!Z.eqb_eq.
 intros [[[[-> ->] A] B] C]. rewrite (sound _ _ A),(sound _ _ B),(sound _ _ C).
 reflexivity.
Qed.
Section Frame.
Variables d st : State.
Hypothesis H : observed d st.
Lemma empty xs : audit table xs = true -> chosen st xs = None ->
 Forall (fun p => ev d st (ref (gate (fst p))) = value 1 0) xs.
Proof.
 induction xs as [|[p r] tl IH];[constructor|]. cbn [audit chosen].
 rewrite !andb_true_iff. intros [[G _] A].
 destruct (flag_of st (gate p)) eqn:E;[discriminate|]. intro C.
 constructor;[|exact (IH A C)]. pose proof (StqWrite.flagbit _ _ H _ (at_gate _ G)) as R.
 rewrite E in R. exact R.
Qed.
Lemma no_fire xs p : List.length xs = 8%nat ->
 Forall (fun p => ev d st (ref (gate (fst p))) = value 1 0) xs ->
 drives p 1 (VExprUniOp VUniOr (merged_expr xs)) -> flag_of st p = false.
Proof.
 intros L V D. unfold merged_expr in D.
 remember (map (fun p => ref (gate (fst p))) xs) as es.
 assert (W:Forall (fun e => ev d st e = value 1 0) es).
 { subst es. apply Forall_map. exact V. }
 assert (N:List.length es=8%nat) by (subst es;now rewrite map_length).
 clear L V Heqes xs.
 destruct es as [|a [|b [|c [|f [|g [|h [|j [|k [|u tl]]]]]]]]];try discriminate.
 do 8 (inversion W as [|? ? T M];subst;clear W;rename M into W;let n:=fresh "E" in rename T into n).
 assert (Z:rd d st (id p) = value 1 0).
 { apply (compute _ _ H _ _ _ _ _ _ D).
   unfold ev,Select.tree_of,Select.tree,join,RV.resize,RV.cast in *. cbn [evalExpr sfbits].
   repeat match goal with U:evalExpr _ _ _ _ _ _ = _ |- _ => rewrite U end. reflexivity. }
 unfold flag_of,flag. rewrite (Stq.result _ _ H _ _ _ _ D Z). reflexivity.
Qed.
Lemma won q : 0<=q<64 -> allocated st q = true ->
 exists r, winner st q = Some r /\ In r lanes /\ dispatched st q = tag_pair st r.
Proof.
 intros B A. destruct (winner st q) as [r|] eqn:E.
 - exists r. exact (conj eq_refl (conj (origin _ _ _ B E) (packet_from d st H _ _ B E))).
 - pose proof (verified _ B) as T. unfold verify in T. cbv zeta in T.
   rewrite !andb_true_iff,Nat.eqb_eq in T. destruct T as [[[_ F] L] C].
   pose proof (no_fire _ _ L (empty _ C E) (driver _ _ F)) as X. unfold allocated in A. congruence.
Qed.
End Frame.
Theorem recent start0 env snapshots j q k :
 DutTrace.legal start0 env snapshots j -> 0<=q<64 -> latest snapshots j q = Some k ->
 let st := fst (snapshots k) in
 exists r, winner st q = Some r /\ In r lanes /\ identity (fst (snapshots j)) q = tag_pair st r.
Proof.
 intros L B E st. destruct (proj1 (most_recent _ _ _ _) E) as [K [A _]].
 destruct (Frame.at_edge _ _ _ _ (MatchPath.earlier _ _ _ _ k L ltac:(lia))) as [d H].
 rewrite (reconstructed _ _ _ _ q L B). unfold provenance. rewrite E.
 exact (won d st H _ B A).
Qed.
End LdOwnerWinner.
