From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaNative.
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

From Huma Require Import HumaDutPc.

From Huma Require Import HumaDutMatchExtract HumaDutMatchTree HumaDutMatchFtqLogic.
From Huma Require Import HumaDutWbRobMask.

From Huma Require Import HumaDutReclaim.

From Huma Require Import HumaDutGprPositiveMask.

From Huma Require Import HumaDutNpcDeepIqLayout.

From Huma Require Import HumaDutStqFastTypeQBDReady.
From Huma Require Import HumaDutStqFastTypeQBWidthSelect HumaDutStqFastTypeQBDOneHot HumaDutStqFastTypeQBStdIssue HumaDutStqFastTypeAmoTree.
From Huma Require Import HumaDutStqFastTypeQBDRead HumaDutStqFastTypeQBDMask HumaDutStqFastTypeQBDFf HumaDutStqFastTypeQBDRow HumaDutStqFastTypeQBStdCond HumaDutStqFastTypeQBStdWire HumaDutStqFastTypeQBStdEdge HumaDutGprPermitPins HumaDutLoadCore HumaDutReadRoute HumaDutCsrIrq HumaDutArbKill.
Import LoadLogic ReadZero MatchTree MatchExtract MatchFtqBus StqFastTypeQBDReady.
From Huma Require Import HumaDutBus HumaDutGuard HumaDutTrace HumaDutEdge HumaDutMatchDecodeBus HumaDutTrapLogic HumaDutRobDoneHead HumaDutRobDoneCursor HumaDutWbBase HumaDutPipelineLoadBusyPins HumaDutStqFastTypeQBWakeSelect.
Import Bus PipelineLoadBusyPins.
From Huma Require Import HumaDutStore HumaDutPack HumaDutPipelineLoadBusyEdge HumaDutCapture.
Import PipelineLoadBusyEdge NativeStore.
From Huma Require Import HumaDutPipelineLoadBusyBus HumaDutStqFastTypeQBDHistory HumaDutStqFastTypeQBDTag HumaDutStqFastTypeQBDUnique HumaDutStqFastTypeQBStdSlots HumaDutStqFastTypeAmoBus HumaDutStqFastTypeQBStdNormal HumaDutStqDataIssue HumaDutWbRobRetained HumaDutMatchDiagTrace HumaDutStqWrite.
From Huma Require Import HumaDutStqFastTypeQBWidthExclusive HumaDutStqFastTypeAmoWrite HumaDutSelect.
From Huma Require Import HumaDutNpcDeepLdIqLayout HumaDutNpcDeepLdIqStage HumaDutNpcDeepLdIqOneHot.
Module PipelineLoadBusyMask.
Module B:=StqFastTypeAmoBus.
Definition bundle (f:nat->tap):=B.Cat (B.Cat (B.Wire 1 (f 5%nat)) (B.Wire 1 (f 4%nat))) (B.Cat (B.Cat (B.Wire 1 (f 3%nat)) (B.Wire 1 (f 2%nat))) (B.Cat (B.Wire 1 (f 1%nat)) (B.Wire 1 (f 0%nat)))).
Definition request l:=nth l [(L 22806 744 977);(L 22819 744 980);(L 22831 744 1047);(L 22845 744 1050);(L 22858 744 1053);(L 22871 744 1056)] z.
Definition feed l:=let x:=request l in Tap (id x) 1 None (ReadZero.page x) (idx x).
Definition mask i l:= NpcDeepLdIqLayout.put i l.
Definition bits i:=nth i [(L 22943 751 386);(L 23004 751 387);(L 23065 751 388);(L 23127 751 389);(L 23187 751 390);(L 23249 751 391);(L 23310 751 392);(L 23371 751 393);(L 23431 751 394);(L 23493 751 395);(L 23554 751 396);(L 23615 751 397);(L 23675 751 398);(L 23737 751 399);(L 23798 751 400);(L 23859 751 401);(L 23919 751 402);(L 23981 751 403);(L 24044 751 404);(L 24106 751 405);(L 24168 751 406);(L 24232 751 407);(L 24295 751 408);(L 24357 751 409);(L 24420 751 410);(L 24481 751 411);(L 24541 751 412);(L 24602 751 413);(L 24663 751 414);(L 24725 751 415);(L 24786 751 416);(L 24847 751 417);(L 24907 751 418);(L 24969 751 419);(L 25031 751 420);(L 25092 751 421);(L 25152 751 422);(L 25214 751 423);(L 25275 751 424);(L 25336 751 425);(L 25396 751 426);(L 25458 751 427);(L 25519 751 428);(L 25582 751 429);(L 25645 751 430);(L 25708 751 431);(L 25770 751 432);(L 25833 751 433);(L 25896 751 434);(L 25959 751 435);(L 26020 751 436);(L 26081 751 437);(L 26142 751 438);(L 26204 751 439);(L 26264 751 440);(L 26325 751 441);(L 26385 751 442);(L 26446 751 443);(L 26506 751 444);(L 26567 751 445);(L 26628 751 446);(L 26690 751 447);(L 26751 751 448);(L 26812 751 449)] z.
Lemma valid : B.valid (bundle feed).
Proof. vm_compute;repeat constructor;discriminate. Qed.
Lemma valid_mask i:(i<64)%nat -> B.valid (bundle (mask i)).
Proof.
 intros I. assert (P:forall l,(l<6)%nat -> B.valid (B.Wire 1 (mask i l))).
 { intros l J. split;[lia|]. split.
   - do 6 (destruct l;[vm_compute;auto|]);lia.
   - change (0<=Z.of_nat i /\ Z.of_nat i+1<=64 /\ 64<2^32). lia. }
 unfold bundle. split;[|split].
 - refine (conj (P 5%nat ltac:(lia)) (conj (P 4%nat ltac:(lia)) _)). cbn [B.width]. lia.
 - split;[|split].
   + refine (conj (P 3%nat ltac:(lia)) (conj (P 2%nat ltac:(lia)) _)). cbn [B.width]. lia.
   + refine (conj (P 1%nat ltac:(lia)) (conj (P 0%nat ltac:(lia)) _)). cbn [B.width]. lia.
   + cbn [B.width]. lia.
 - cbn [B.width]. lia.
Qed.
Definition spec_b f i:=
 StqFastTypeQBDMask.drives_b f (bits i) 6 (VExprBinOp VBinBAnd (B.expr (bundle (mask i))) (B.expr (bundle feed))) &&
 StqFastTypeQBDMask.drives_b f (birth (line i)) 1 (VExprUniOp VUniOr (op (bits i))).
Lemma verified : let f:=WbRobMask.cache [751;755]%nat in forallb (spec_b f) (seq 0 64)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma spec i:(i<64)%nat ->
 drives (bits i) 6 (VExprBinOp VBinBAnd (B.expr (bundle (mask i))) (B.expr (bundle feed))) /\
 drives (birth (line i)) 1 (VExprUniOp VUniOr (op (bits i))).
Proof.
 intro I. pose proof (proj1 (forallb_forall _ _) verified i (proj2 (in_seq 64 0 i) ltac:(lia))) as X.
 destruct (andb_prop _ _ X) as [D E]. exact (conj (StqFastTypeQBDMask.drives_ok _ _ _ _ D) (StqFastTypeQBDMask.drives_ok _ _ _ _ E)).
Qed.
Lemma extract d st f l : observed d st -> B.valid (bundle f) -> (l<6)%nat ->
 Z.testbit (B.val st (bundle f)) (Z.of_nat l)=(pick st 1 (f l)=?1).
Proof.
 intros H V L0. rewrite <- Reclaim.extract by lia.
 change ((StqWrite.cut (B.val st (bundle f)) (Z.of_nat l) 1=?1)=(pick st 1 (f l)=?1)).
 rewrite (B.slice _ _ (bundle f) (Z.of_nat l) 1 (Some (f l)) H V ltac:(lia) ltac:(lia)
   ltac:(change (Z.of_nat l+1<=6);lia) ltac:(do 6 (destruct l;[reflexivity|]);lia)). reflexivity.
Qed.
Theorem chosen d st i l : observed d st -> (i<64)%nat -> (l<6)%nat ->
 pick st 1 (NpcDeepLdIqLayout.put i l)=1 -> incoming st i=false ->
 flag st (id (request l))=false.
Proof.
 intros H I L0 X Z. destruct (spec _ I) as [D E].

 pose proof (valid_mask _ I) as V.
 destruct (wiring _ _ H _ _ _ _ _ _ D ltac:(lia)
    (clear_bits d st 6 ltac:(lia) _ _ _ _ (B.evaluate _ _ _ H V) (B.evaluate _ _ _ H valid))) as [N Y].
 set (b:=Z.land (B.val st (bundle (mask i))) (B.val st (bundle feed))) in *.
 assert (G:PhysicalGuard.read d st (id (birth (line i))) (negb (b=?0))).
 { apply (compute _ _ H _ _ _ _ _ _ E). unfold ev,RV.resize,RV.cast,op in *. cbn [evalExpr] in Y |- *.
   rewrite Y. change (value 1 (Z.land ((Z.b2z (negb ((b mod 2^6)=?0)) mod 2) mod 2) 1)=value 1 (Z.b2z (negb (b=?0)))).
   rewrite (Z.mod_small _ _ N). destruct (b=?0);reflexivity. }
 unfold incoming in Z. rewrite (ReadRoute.bit_value _ _ _ _ G),negb_false_iff,Z.eqb_eq in Z.
 pose proof (f_equal (fun x=>Z.testbit x (Z.of_nat l)) Z) as W. cbv beta in W. unfold b in W.
 rewrite Z.land_spec,Z.bits_0,(extract _ _ _ _ H V L0),(extract _ _ _ _ H valid L0) in W.
 unfold mask in W. rewrite X,Z.eqb_refl,andb_true_l in W. exact W.
Qed.
End PipelineLoadBusyMask.
