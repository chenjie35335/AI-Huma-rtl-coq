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
 HumaDutLdOwnerOrigin HumaDutMatchDispatch HumaDutNpcDeepLdArrival HumaDutLdOwnerHistory HumaDutMatchPipeEdge HumaDutNpcDeepRelay.
Import NpcDeepLdIqHistory NpcDeepLdSample.
Module NpcDeepLdIqOrigin.
Definition addr st m:=StqWrite.cut (word st (NpcDeepLdIqTree.ldq m)) 0 6.
Definition number st m:=Z.to_nat (NpcDeepLdIqRank.rank st m).
Definition fired st m:=RobEnqueue.active st m /\
 StqWrite.flag_of st (NpcDeepLdIqRequest.fire m)=true.
Lemma port p : (p<6)%nat -> NpcDeepLdIqLayout.port p=NpcDeepLdIqRoute.port p.
Proof. intro P. do 6 (destruct p;[reflexivity|]);lia. Qed.
Lemma id_pair st m:(m<8)%nat ->
 (StqWrite.cut (word st (NpcDeepLdIqTree.rob m)) 0 7 mod 128,
  StqWrite.cut (word st (NpcDeepLdIqTree.epoch m)) 0 1 mod 2)=LdOwnerOrigin.assigned st m.
Proof.
 intro M. rewrite !StqWrite.cut_zero by lia.
 change ((word st (NpcDeepLdIqTree.rob m) mod 128 mod 128,word st (NpcDeepLdIqTree.epoch m) mod 2 mod 2)=LdOwnerOrigin.assigned st m).
 rewrite !Z.mod_mod by lia. do 8 (destruct m;[reflexivity|]);lia.
Qed.
Lemma decode d st z p m:observed d st -> (m<8)%nat -> NpcDeepLdIqRoute.owns st m p ->
 same z (payload st p) ->
 StqWrite.cut z 6 6=addr st m /\
 (StqWrite.cut z 19 7 mod 128,StqWrite.cut z 5 1 mod 2)=LdOwnerOrigin.assigned st m.
Proof.
 intros H M O Y. unfold payload in Y. rewrite (port _ (proj1 O)),(NpcDeepLdIqRoute.forwarded _ _ H _ _ M O) in Y.
 set (b:=NpcDeepLdIqTree.bus m) in *.
 assert (T:forall x u n,MatchTree.width_of_tree b=168 ->
   MatchExtract.seek b u n=Some (x,0) -> 0<=u -> 0<n -> u+n<=123 ->
   StqWrite.cut (GprOpIqPacket.payload (NpcDeepLdIqTree.contents st b)) u n=StqWrite.cut (word st x) 0 n).
 { intros x u n W V A B C. unfold GprOpIqPacket.payload. rewrite StqWrite.cut_split by lia.
   rewrite (proj2 (Z.ltb_lt u 123) ltac:(lia)).
   change (StqWrite.cut (StqWrite.cut (NpcDeepLdIqTree.contents st b) 0 123) (u-0) n=StqWrite.cut (word st x) 0 n) || replace u with (u-0) at 1 by lia.
   rewrite (NpcDeepRelay.sub _ 0 123 u n ltac:(lia) A B C).
   exact (NpcDeepLdIqTree.extract _ _ _ _ _ _ (NpcDeepLdIqTree.well_bus _ M) A B ltac:(fold b;lia) V). }
 destruct (NpcDeepLdIqTree.wires _ M) as (W&Q&E&R&_).
 pose proof (Y NpcDeepLdIqFf.Ldq) as X. pose proof (Y NpcDeepLdIqFf.Rob) as U. pose proof (Y NpcDeepLdIqFf.Epoch) as V.
 unfold MatchExtract.cut in X,U,V. cbn [NpcDeepLdIqFf.start NpcDeepLdIqFf.width] in X,U,V.
 rewrite X,U,V,(T _ _ _ W Q ltac:(lia) ltac:(lia) ltac:(lia)),
  (T _ _ _ W E ltac:(lia) ltac:(lia) ltac:(lia)),(T _ _ _ W R ltac:(lia) ltac:(lia) ltac:(lia)).
 exact (conj eq_refl (id_pair _ _ M)).
Qed.
Definition event env (s:nat->IFF) t q k m :=
 (S k<t)%nat /\ fired (fst(s k)) m /\ addr (fst(s k)) m=q /\
 LdOwnerOrigin.assigned (fst(s k)) m=LdOwnerHistory.provenance s t q /\
 valid (fst(s k)) (number (fst(s k)) m) /\
 token s (Nat.pred k) (number (fst(s k)) m) (Nat.pred t) /\
 (forall u,(k<=u<Nat.pred t)%nat -> PipelineOccupancy.running env s u) /\
 DutTrace.signal (env (Nat.pred t)) reset_n_id 1 1.
Theorem find init env s t q:DutTrace.legal init env s t -> NpcDeepLdArrival.request env s t q ->
 exists k m,(0<k)%nat /\ event env s t q k m.
Proof.
 destruct t as [|j];[contradiction|]. intros L (R&r&I&F&Q&J).
 assert (K:(0<j)%nat).
 { destruct j;[|lia]. destruct L as (a&b&c&d&_&_&_&_&_&Z0&_). discriminate (Retire.unique _ _ _ _ _ R Z0). }
 destruct (source _ _ _ _ _ (DutEdge.previous _ _ _ _ L) K I F) as (h&p&T&[P A]&Y&M).
 assert (B:(S(S h)<=j)%nat) by (destruct T as [i [[B _] _]];exact B).
 destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ (S h) L ltac:(lia))) as [d H].
 destruct (NpcDeepLdIqDispatch.recover _ _ _ H P A) as (m&D&O&U&Fire).
 destruct (decode _ _ _ _ _ H (proj1 D) O M) as [X Z0].

 exists (S h),m. split;[lia|]. unfold event. cbn [Nat.pred]. unfold number. rewrite <- U.
 split;[lia|]. exact (conj (conj D Fire) (conj (eq_trans (eq_sym X) Q) (conj (eq_trans (eq_sym Z0) J)
  (conj (conj P A) (conj T (conj Y R)))))).
Qed.
End NpcDeepLdIqOrigin.
