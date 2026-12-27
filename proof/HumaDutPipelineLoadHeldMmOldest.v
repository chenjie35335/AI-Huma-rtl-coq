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
 HumaDutNpcDeepLdFlush HumaDutNpcDeepLdMmio HumaDutExLoadAgPins HumaDutLdOwnerPins
 HumaDutStq HumaDutNpcBankCheck HumaDutResultCheck.
From Huma Require Import HumaDutNpcDeepLdEval.
From Huma Require Import HumaDutNpcDeepLdWires.
From Huma Require Import HumaDutNpcDeepLdResponse HumaDutNpcDeepLdKeep HumaDutPipelineLoadHeldMmGrant HumaDutPipelineLoadHeldMmLdq.
From Huma Require Import HumaDutPipelineLoadHeldMmHead HumaDutLoadAddress HumaDutReadRoute HumaDutExLoadResponse.
Module PipelineLoadHeldMmOldest.
Import ReadZero NpcBankCheck NpcDeepLdEval NpcDeepLdWires.
Local Opaque wires ExLoadArray.base PipelineLoadHeldMmHead.bank.
Lemma guards d st q:observed d st -> 0<=q<64 -> Z.testbit (word st 129069) q=true ->
 flag st (id (wires q 61%nat))=true /\ flag st (id (wires q 62%nat))=true.
Proof.
 intros H Q T.
 pose proof (verified _ Q) as V. unfold check in V. set (p:=wires q) in *.
 destruct (andb_prop _ _ V) as [Va Vb]. clear V.
 destruct (andb_prop _ _ Va) as [Vaa Vab]. clear Va.
 destruct (andb_prop _ _ Vaa) as [Vaaa Vaab]. clear Vaa.
 destruct (andb_prop _ _ Vaaa) as [Vaaaa Vaaab]. clear Vaaa.
 destruct (andb_prop _ _ Vaaaa) as [Vaaaaa Vaaaab]. clear Vaaaa.
 destruct (andb_prop _ _ Vaaaaa) as [C1 C2]. clear Vaaaaa.
 destruct (andb_prop _ _ Vaaaab) as [C3 C4]. clear Vaaaab.
 destruct (andb_prop _ _ Vaaab) as [Vaaaba Vaaabb]. clear Vaaab.
 destruct (andb_prop _ _ Vaaaba) as [C5 C6]. clear Vaaaba.
 apply Z.eqb_eq in C6.
 destruct (andb_prop _ _ Vaaabb) as [C7 Vaaabbb]. clear Vaaabb.
 apply Z.eqb_eq in C7.
 destruct (andb_prop _ _ Vaaabbb) as [C8 C9]. clear Vaaabbb.
 apply Z.eqb_eq in C8.
 apply Z.eqb_eq in C9.
 destruct (andb_prop _ _ Vaab) as [Vaaba Vaabb]. clear Vaab.
 destruct (andb_prop _ _ Vaaba) as [Vaabaa Vaabab]. clear Vaaba.
 destruct (andb_prop _ _ Vaabaa) as [C10 C11]. clear Vaabaa.
 apply Z.eqb_eq in C10.
 apply Z.eqb_eq in C11.
 destruct (andb_prop _ _ Vaabab) as [C12 C13]. clear Vaabab.
 destruct (andb_prop _ _ Vaabb) as [Vaabba Vaabbb]. clear Vaabb.
 destruct (andb_prop _ _ Vaabba) as [C14 C15]. clear Vaabba.
 destruct (andb_prop _ _ Vaabbb) as [C16 Vaabbbb]. clear Vaabbb.
 destruct (andb_prop _ _ Vaabbbb) as [C17 C18]. clear Vaabbbb.
 destruct (andb_prop _ _ Vab) as [Vaba Vabb]. clear Vab.
 destruct (andb_prop _ _ Vaba) as [Vabaa Vabab]. clear Vaba.
 destruct (andb_prop _ _ Vabaa) as [Vabaaa Vabaab]. clear Vabaa.
 destruct (andb_prop _ _ Vabaaa) as [C19 C20]. clear Vabaaa.
 assert (Y:flag st (id (p 57%nat))=true).
 { destruct (flag st (id (p 57%nat))) eqn:Z;[reflexivity|].
   rewrite (NpcDeepLdMmio.selected d st q _ H Q (field _ _ C12) Z) in T. discriminate. }
 unfold wiretest in C14,C16,C18. unfold test in C13.
 apply drive_ok in C13,C14,C16,C18.
 pose proof (logical _ _ H _ _ _ _ _ C14 (tap_bit _ _ H _ _ _ (width_of _ _ _ C13)) (tap_bit _ _ H _ _ _ (width_ok _ _ _ C15))) as A.
 pose proof (logical _ _ H _ _ _ _ _ C16 A (tap_bit _ _ H _ _ _ (width_ok _ _ _ C17))) as B.
 pose proof (logical _ _ H _ _ _ _ _ C18 B (tap_bit _ _ H _ _ _ (width_ok _ _ _ C19))) as C.
 rewrite (ReadRoute.bit_value _ _ _ _ C),!andb_true_iff in Y.
 destruct Y as [[[_ E] F] _]. exact (conj E F).
Qed.
Import PipelineLoadHeldMmHead.
Definition oldest st q:=
 let n:=LdOwnerRead.index st q in
 (if flag st 322242 then word st 322243=n else flag st 57662=true /\ word st 58620=n) /\
 parts (word st (LdOwnerRead.ff q 18)) (word st (LdOwnerRead.ff q 19)) 1 6=
 parts (word st 247223) (word st 247224) 1 6.
Lemma equal d st (H:observed d st) k w e f x y :
  drives k 1 (VExprBinOp VBinEq e f) ->
  good d st w e x -> good d st w f y -> PhysicalGuard.read d st (id k) (x =? y).
Proof.
  intros T [X A] [Y C]. apply (compute _ _ H _ _ _ _ _ _ T).
  unfold ev,RV.resize,RV.cast. cbn [evalExpr]. unfold ev in A,C. rewrite A,C.
  change (ev d st (RV.resize 1 (RV.lit 1 (Z.b2z ((x mod 2^w) =? (y mod 2^w))))) =
    value 1 (Z.b2z (x =? y))).
  rewrite (Z.mod_small _ _ X),(Z.mod_small _ _ Y). destruct (x =? y); reflexivity.
Qed.
Lemma selected d st:observed d st -> flag st 157114=true -> oldest st (PipelineLoadHeldMmLdq.idx st).
Proof.
 intros H G.
 destruct (PipelineLoadHeldMmGrant.grant _ _ H G) as [Q T]. set (q:=PipelineLoadHeldMmLdq.idx st) in *.
 destruct (guards _ _ _ H Q T) as [V W].
 pose proof (proj1 (forallb_forall _ _) PipelineLoadHeldMmHead.verified (Z.to_nat q) ltac:(apply in_seq;lia)) as X.
 unfold PipelineLoadHeldMmHead.check in X. rewrite Z2Nat.id in X by lia. cbv zeta in X.
 rewrite !andb_true_iff,!Z.eqb_eq in X.
 destruct X as [[[[[[[[[[On Wr] Sn] O] R] S] U] L0] B] A] D].
 apply width_ok in O,R,S. apply drive_ok in U,L0,B,A,D. unfold cmp in U,L0,D.
 assert (W322243:atwidth (L 322243 348 143) 7) by (vm_compute;repeat constructor;discriminate).
 assert (W322242:atwidth (L 322242 348 142) 1) by (vm_compute;repeat constructor;discriminate).
 assert (W58620:atwidth (L 58620 32 478) 7) by (vm_compute;repeat constructor;discriminate).
 assert (W57662:atwidth (L 57662 8 977) 1) by (vm_compute;repeat constructor;discriminate).
 assert (W247223:atwidth (L 247223 856 713) 1) by (vm_compute;repeat constructor;discriminate).
 assert (W247224:atwidth (L 247224 856 714) 6) by (vm_compute;repeat constructor;discriminate).
 pose proof (PhysicalPc.get _ _ H _ _ _ _ O) as P.
 pose proof (equal _ _ H _ _ _ _ _ _ U (PhysicalPc.get _ _ H _ _ _ _ W322243) P) as X1.
 pose proof (equal _ _ H _ _ _ _ _ _ L0 (PhysicalPc.get _ _ H _ _ _ _ W58620) P) as X2.
 pose proof (logical _ _ H _ _ _ _ _ B (tap_bit _ _ H _ _ _ W57662) X2) as X3.
 pose proof (ExLoadResponse.conditional _ _ H _ 1 _ _ _ _ _ _ ltac:(lia) A (tap_bit _ _ H _ _ _ W322242)
    (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ U)) (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ B))) as Y.
 pose proof (equal _ _ H _ _ _ _ _ _ D
   (LoadAddress.combine d st 1 6 (op(wrap(bank q))) (op(snap(bank q))) _ _ ltac:(lia) ltac:(lia) (PhysicalPc.get _ _ H _ _ _ _ R) (PhysicalPc.get _ _ H _ _ _ _ S))
   (LoadAddress.combine d st 1 6 (node 247223) (node 247224) _ _ ltac:(lia) ltac:(lia) (PhysicalPc.get _ _ H _ _ _ _ W247223) (PhysicalPc.get _ _ H _ _ _ _ W247224))) as X4.
 cbv [id] in X1,X2,X3,Y,X4,V,W. unfold oldest,LdOwnerRead.index. rewrite <-On,<-Wr,<-Sn.
 rewrite Z.mod_small by exact (proj1 P).
 split.
 - unfold flag in V. rewrite Y in V. destruct (flag st 322242).
   + change (flag st (id (hi (bank q)))=true) in V. cbv [id] in V. rewrite (ReadRoute.bit_value _ _ _ _ X1) in V. exact (proj1 (Z.eqb_eq _ _) V).
   + change (flag st (id (both (bank q)))=true) in V. cbv [id] in V. rewrite (ReadRoute.bit_value _ _ _ _ X3),andb_true_iff,Z.eqb_eq in V. exact V.
 - rewrite (ReadRoute.bit_value _ _ _ _ X4),Z.eqb_eq in W. exact W.
Qed.
End PipelineLoadHeldMmOldest.
