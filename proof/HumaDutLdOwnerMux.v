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
Module LdOwnerMux.
Definition entry st r :=
 parts (word st (id (en r)))
   (parts (parts (grab st (meta r) 6 14) (word st (id (br r))) 14 32)
   (parts (grab st (meta r) 0 6) (word st (id (waitbit r))) 6 1) 46 7) 1 53.
Definition tag_pair st r := (grab st (meta r) 7 7 mod 128,grab st (meta r) 6 1 mod 2).
Fixpoint chosen st (xs:list (branch*lane)) := match xs with
 | [] => None
 | (p,r)::tl => if flag_of st (gate p) then Some r else chosen st tl end.
Definition winner st q := chosen st (path q).
Definition value_of st xs := match chosen st xs with Some r => entry st r | None => 0 end.
Lemma packed st r :
 let x := cut (entry st r) 39 8 in (cut x 1 7 mod 128,cut x 0 1 mod 2) = tag_pair st r.
Proof.
 unfold entry,grab,tag_pair. cbv zeta.
 do 3 (rewrite cut_split by lia;cbv [Z.ltb Z.compare Pos.compare Pos.compare_cont Z.sub Z.opp Z.add Z.pos_sub Pos.pred_double Z.pred_double Z.succ_double Z.double Pos.add Pos.add_carry Pos.succ]).
 repeat rewrite StqDataReg.nested by lia. reflexivity.
Qed.
Lemma route_verified x r xs :
 muxed table x r xs = true ->
 drives (res x) 54 (VExprCond (ref (gate x)) (stack r) (target xs)).
Proof.
 unfold muxed,drives. rewrite cached.
 destruct (row_at cells _ _) as [[k w b a e]|];[|discriminate].
 destruct b,a;try discriminate.
 repeat match goal with
 | |- context [match ?x with _ => _ end] => destruct x;try discriminate
 end.
 rewrite !andb_true_iff,!Z.eqb_eq.
 intros [[[[[[-> ->] A] B] C] D] E].
 rewrite (sound _ _ A),(sound _ _ B),(sound _ _ C),(sound _ _ D),(sound _ _ E).
 reflexivity.
Qed.
Lemma at_gate p : seen table p (id p) 1 = true -> member (row_at cells) p 1.
Proof.
 unfold seen,member. rewrite cached. destruct (row_at cells _ _) as [[k w b a e]|];[|discriminate].
 destruct a;[discriminate|]. rewrite !andb_true_iff,!Z.eqb_eq. tauto.
Qed.
Lemma inputs_checked q : List.length (path q) = 8%nat -> map snd (path q) = lanes.
Proof.
 unfold path. generalize (nth (Z.to_nat q) paths []).
 intros [|a [|b [|c [|d [|e [|f [|g [|h tl]]]]]]]];try discriminate;destruct tl;reflexivity.
Qed.
Lemma origin st q r : 0<=q<64 -> winner st q = Some r -> In r lanes.
Proof.
 intros B. pose proof (verified q B) as T. unfold verify in T. cbv zeta in T.
 rewrite !andb_true_iff,Nat.eqb_eq in T. rewrite <- (inputs_checked _ (proj2 (proj1 T))).
 unfold winner. generalize (path q). induction l as [|[x a] tl IH];[discriminate|].
 cbn [chosen map]. destruct (flag_of st (gate x));[intro E;inversion E;now left|].
 intro E. right. exact (IH E).
Qed.
Section Frame.
Variables d st : State.
Hypothesis H : observed d st.
Lemma decode r : valid r -> good d st 54 (stack r) (entry st r).
Proof.
 intros (A & B & C & D). unfold stack,entry.
 apply (LoadAddress.combine _ _ 1 53);try lia.
 - apply (StqWrite.full d st H);[lia|exact A].
 - apply (LoadAddress.combine _ _ 46 7);try lia.
   + apply (LoadAddress.combine _ _ 14 32);try lia.
     * apply (fragment d st H);try lia;exact B.
     * apply (StqWrite.full d st H);[lia|exact C].
   + apply (LoadAddress.combine _ _ 6 1);try lia.
     * apply (fragment d st H);try lia;exact B.
     * apply (StqWrite.full d st H);[lia|exact D].
Qed.
Lemma evaluate xs : audit table xs = true -> Forall valid (map snd xs) ->
 good d st 54 (target xs) (value_of st xs).
Proof.
 induction xs as [|[x a] tl IH];[intros;unfold value_of;cbn [chosen];split;[lia|reflexivity]|].
 cbn [audit]. rewrite !andb_true_iff. intros [[A B] C] T. inversion T as [|? ? X Y];subst.
 pose proof (mux d st H _ _ _ _ _ _ _ _ _ _ (route_verified _ _ _ B) ltac:(lia)
   (StqWrite.flagbit _ _ H _ (at_gate _ A)) (decode a X) (IH C Y)) as V.
 unfold value_of in *. cbn [chosen]. destruct (flag_of st (gate x));exact V.
Qed.
Lemma dispatch_word q : 0<=q<64 ->
 word st (id (payload (route q))) = value_of st (path q).
Proof.
 intro B. pose proof (verified _ B) as T. unfold verify in T. cbv zeta in T.
 rewrite !andb_true_iff,Nat.eqb_eq in T. destruct T as [[[A _] L] M].
 assert (P:Forall valid (map snd (path q))) by (rewrite inputs_checked by exact L;exact sources).
 destruct (evaluate _ M P) as [_ V]. rewrite <- (sound _ _ A) in V.
 destruct (LdOwnerPins.valid _ B) as [_ [U _]].
 change (rd d st (id (payload (route q))) = value 54 (value_of st (path q))) in V.
 rewrite (proj1 (Frame.typed _ _ H _ _ _ _ U)) in V. unfold word. now rewrite V.
Qed.
Lemma packet_from q r : 0<=q<64 -> winner st q = Some r ->
 dispatched st q = tag_pair st r.
Proof.
 intros B T. unfold dispatched,incoming,grab. rewrite (dispatch_word q B).
 unfold value_of. unfold winner in T. rewrite T. apply packed.
Qed.
End Frame.
End LdOwnerMux.
