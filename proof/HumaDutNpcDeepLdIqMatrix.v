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
From Huma Require Import HumaDutEdge HumaDutLoadCore HumaDutReadZero HumaDutMatchDecodeBus
 HumaDutRobDoneHead HumaDutRobDoneCursor HumaDutCsrIrq HumaDutReadRoute HumaDutIssueHistory HumaDutMatchPipeEdge HumaDutPipelineIssue.
From Huma Require Import HumaDutPipelineOccupancy HumaDutNpcDeepLdIqStage HumaDutNpcDeepLdIqReady HumaDutNpcDeepLdIqOcc HumaDutWbRobMask HumaDutGprPermitPins HumaDutGprPositiveMask HumaDutStq HumaDutRobFlags HumaDutReclaim HumaDutNpcBankCheck HumaDutResultCheck.
From Huma Require Import HumaDutNpcDeepLdIqLayout HumaDutNpcDeepLdIqActive HumaDutNpcDeepLdIqWrite
 HumaDutNpcDeepLdIqRead HumaDutNpcDeepLdIqOneHot HumaDutNpcDeepLdIqStay HumaDutNpcDeepLdIqPop
 HumaDutNpcDeepLdIqExclusive HumaDutNpcDeepLdIqOrder HumaDutNpcDeepLdIqAllocated HumaDutNpcDeepLdIqSingle
 HumaDutNpcDeepLdIqGrant HumaDutNpcDeepLdIqCurrent HumaDutNpcDeepLdIqEdge HumaDutNpcDeepLdIqFf
 HumaDutNpcDeepLdPulse HumaDutNpcDeepLdSample HumaDutNpcDeepLdLine HumaDutGprIqMask
 HumaDutWbRobRetained HumaDutGprOpIqPacket HumaDutMatchExtract.
Import Bus LoadLogic ReadZero NpcDeepLdIqLayout NpcDeepLdIqReady NpcDeepLdIqStage NpcDeepLdIqStay
  WbRobRetained NpcDeepLdIqEdge.
From Huma Require Import HumaDutNpcDeepLdIqHistory HumaDutNpcDeepLdIqCount HumaDutNpcDeepLdIqDispatch
 HumaDutNpcDeepLdIqTree HumaDutNpcDeepLdIqRoute HumaDutNpcDeepLdIqRequest
 HumaDutRobDoneEnqueue HumaDutRobDoneDispatch HumaDutWbRobEnqueue HumaDutStqWrite HumaDutMatchTree
 HumaDutLdOwnerOrigin HumaDutMatchDispatch HumaDutNpcDeepLdArrival HumaDutLdOwnerHistory HumaDutMatchPipeEdge.
Import NpcDeepLdIqHistory NpcDeepLdSample.
From Huma Require Import HumaDutNpcDeepLdIqOrigin HumaDutNpcDeepLdIntact HumaDutNpcDeepLdWindow HumaDutNpcDeepLdState HumaDutLdOwnerRead HumaDutWbRobTransition HumaDutWbRobFall HumaDutStqFastTypeQPlain HumaDutNpcDeepPartGeneration.
Import NpcDeepLdIqOrigin NpcDeepLdWindow NpcDeepLdIntact NpcDeepLdArrival.
From Huma Require Import HumaDutNpcDeepLdIqUnique HumaDutNpcDeepLifeWait HumaDutRobDoneGrant HumaDutCsrIrq HumaDutReadRoute.
From Huma Require Import HumaDutNpcDeepLdIqTagStep HumaDutNpcDeepLdIqLive HumaDutNpcDeepLdIqMaskPins
 HumaDutStqFastTypeQBClear HumaDutStqFastTypeQBTrace HumaDutStqFastTypeQBDispatch HumaDutStqFastTypeQBOr
 HumaDutStqFastTypeQBMatrix HumaDutRobDoneOffers HumaDutMatchFtqLogic HumaDutNpcDeepMaskBase.

From Huma Require Import HumaDutNpcDeepLdIqLifetime HumaDutNpcDeepLdArmed HumaDutExLoadAgUpdate HumaDutLdOwnerUpdate.
Import NpcDeepLdArmed.

From Huma Require Import HumaDutNpcDeepLdIqGuard HumaDutLdOwnerPins HumaDutStqUpdate
 HumaDutLdOwnerPaths HumaDutLdOwnerMux HumaDutLdOwnerEnable HumaDutLdOwnerWinner
 HumaDutLdOwnerMatrix HumaDutLdOwnerClass HumaDutLdOwnerMatrixRead HumaDutLdOwnerShift
 HumaDutLdOwnerRank HumaDutLdOwnerUnique HumaDutNpcDeepLdPosition HumaDutRobDoneTally.
Import Stq StqUpdate StqWrite LdOwnerPaths LdOwnerMux LdOwnerMatrix LdOwnerClass
 LdOwnerMatrixRead LdOwnerShift LdOwnerHistory NpcDeepLdIqGuard.

From Huma Require Import HumaDutNpcDeepLdIqSources HumaDutNpcDeepLdIqCard
 HumaDutArbMarks HumaDutStqDataForward HumaDutSqNextWaveCert HumaDutSqNextCert
 HumaDutExLoadAgSelect HumaDutRobDoneSend.

From Huma Require Import HumaDutNpcDeepLdIqRaised.
Module NpcDeepLdIqMatrix.
Import NpcDeepLdIqRaised.
Lemma port i:0<=i<8 -> exists r xs,In r LdOwnerPaths.lanes /\ certified r (i,xs).
Proof.
 intros I. assert (D:exists xs,In (i,xs) (List.combine indices matrix)).
 { exists (nth (Z.to_nat (7-i)) matrix []).
   replace i with (7-Z.of_nat (Z.to_nat (7-i))) at 1 by lia.
   assert (B:(Z.to_nat (7-i)<8)%nat) by lia. revert B. generalize (Z.to_nat (7-i)).
   intros n N. do 8 (destruct n;[left;reflexivity|right]);lia. }
 destruct D as [xs D]. pose proof validated as V.
 revert D V. generalize (List.combine indices matrix),LdOwnerPaths.lanes.
 intros l rs D V. induction V as [|r p rs l F R IH];[contradiction|].
 destruct D as [E|E].
 - subst p. exists r,xs. split;[now left|exact F].
 - destruct (IH E) as (y&ys&Y&T). exists y,ys. split;[now right|exact T].
Qed.
Section Run.
Variables d st:State.
Hypothesis H:observed d st.
Lemma gates i x xs ps:0<=i<8 -> chain i (x::xs) ps -> Forall legal ps ->
 Forall (fun p=>at_pin (gate (fst p)) 1) (map adapter (x::xs)) /\
 (selected st i ps<>[] -> Exists (gate_true st) (map adapter (x::xs))).
Proof.
 intros I. revert x xs. induction ps as [|[p r] ps IH];intros x xs T L;[destruct xs;contradiction|].
 inversion L as [|? ? [o [O K]] M];subst.
 assert (W:stage x i (p,r)).
 { destruct xs,ps;cbn [chain] in T;tauto. }
 assert (U:at_pin (mask p) 8).
 { destruct K as (_&_&_&_&_&_&_&_&_&_&_&_&_&_&D). unfold at_pin,Frame.located. unfold drives in D.
   cbn [fst] in D. rewrite D;split;reflexivity. }
 pose proof (decision d st H x i p r (proj1 K) U I W) as E.
 assert (V:at_pin (go x) 1).
 { destruct W as (_&G&_). unfold at_pin,Frame.located. unfold drives in G. rewrite G;split;reflexivity. }
 pose proof (ReadRoute.bit_value _ _ _ _ E) as D.
 change (selected st i ((p,r)::ps)) with
   (if choice st i p then (p,r)::selected st i ps else selected st i ps).
 destruct xs as [|y ys].
 - destruct ps;[|contradiction]. split;[constructor;[exact V|constructor]|].
   destruct (choice st i p);[intro;left;exact D|intro Z;exfalso;apply Z;reflexivity].
 - destruct (IH y ys (proj2 (proj2 T)) M) as [A B].
   split;[constructor;[exact V|exact A]|].
   destruct (choice st i p);[intro;left;exact D|intro Y;right;exact (B Y)].
Qed.
Theorem push i p:0<=i<8 -> In p (selected st i lanes) ->
 let q:=NpcDeepLdIqOrigin.addr st (ordinal p) in 0<=q<64 -> LdOwnerUpdate.allocated st q=true.
Proof.
 intros I P q Q. destruct (port _ I) as (r&xs&G&_&C&L&M&V).
 cbn [fst snd] in C,L,M,V. destruct xs as [|x xs];[discriminate|].
 assert (N:selected st i lanes<>[]) by (intro E;rewrite E in P;contradiction).
 destruct (gates i x xs lanes I C legal_inputs) as [A B].
 apply (NpcDeepLdIqRaised.push _ _ H _ _ Q G (raised _ _ H (map adapter (x::xs)) _ ltac:(rewrite length_map;exact L) A V (B N))).
 destruct (LdOwnerMatrixRead.evaluate d st H i x xs lanes I C legal_inputs) as [[_ D] _].
 destruct (LdOwnerUnique.unique d st H i I N) as [y S0].
 assert (P0:In p lanes) by (apply filter_In in P;tauto).
 rewrite S0 in P. destruct P as [E|[]]. subst y.
 pose proof (proj1 (Forall_forall _ _) sources _ G) as [_ [R _]].
 rewrite <-M in D. change (rd d st (id (meta r)) = value 20 (vector st i lanes)) in D.
 rewrite (proj1 (Frame.typed _ _ H _ _ _ _ R)) in D.
 unfold vector in D. rewrite S0 in D. cbn [map fold_right] in D. rewrite Z.lor_0_r in D.
 assert (U:word st (id (meta r))=code st (snd p)) by (unfold word at 1;now rewrite D).
 unfold grab. rewrite U. exact (NpcDeepLdIqSources.position _ _ P0).
Qed.
End Run.
End NpcDeepLdIqMatrix.
