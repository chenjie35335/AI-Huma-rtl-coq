From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From Huma Require Import HumaNative HumaDutStore HumaDutNpcBankCheck HumaDutReadZero HumaDutLoadCore HumaDutPc
 HumaDutPipelineLoadSample HumaDutPipelineLoadRawClock HumaDutResultCheck
 HumaDutEdge HumaDutTrace HumaDutRetire HumaDutGuard HumaDutPack HumaDutSelect HumaDutReadRoute
 HumaDutArbKill HumaDutCsrIrq HumaDutContNextGate HumaDutReclaim HumaDutStq HumaDutStqWrite
 HumaDutLdOwnerUpdate HumaDutNpcDeepLdGate HumaDutNpcDeepLdState HumaDutNpcDeepLdFlush
 HumaDutNpcDeepLdWindow HumaDutNpcDeepLdAg HumaDutNpcDeepLdKeep HumaDutNpcDeepLdProtect
 HumaDutNpcDeepLdIqLsuBack HumaDutPipelineWriteBranch HumaDutStqFastTypeQNoA.
Module PipelineLoadErase.
Import Bus LoadLogic NpcBankCheck ReadZero NpcDeepLdGate NpcDeepLdFlush.
Definition pin k p n:=L k (Z.to_nat p) (Z.to_nat n).
Definition nodes:=[
((pin 175094 779 65),(pin 175093 753 243));
((pin 175122 779 67),(pin 175120 753 248));
((pin 175151 779 69),(pin 175150 753 253));
((pin 175177 779 71),(pin 175176 753 258));
((pin 175206 779 73),(pin 175205 753 263));
((pin 175232 779 75),(pin 175231 753 268));
((pin 175261 779 77),(pin 175260 753 273));
((pin 175288 779 79),(pin 175287 753 278));
((pin 175317 779 81),(pin 175316 753 283));
((pin 175345 779 83),(pin 175344 753 288));
((pin 175373 779 85),(pin 175372 753 293));
((pin 175401 779 87),(pin 175400 753 298));
((pin 175428 779 89),(pin 175427 753 303));
((pin 175457 779 91),(pin 175456 753 308));
((pin 175485 779 93),(pin 175484 753 313));
((pin 175512 779 95),(pin 175511 753 318));
((pin 175539 779 97),(pin 175538 753 323));
((pin 175566 779 99),(pin 175565 753 328));
((pin 175596 779 101),(pin 175595 753 333));
((pin 175627 779 103),(pin 175626 753 338));
((pin 175655 779 105),(pin 175654 753 343));
((pin 175683 779 107),(pin 175681 753 348));
((pin 175710 779 109),(pin 175709 753 353));
((pin 175737 779 111),(pin 175736 753 358));
((pin 175768 779 113),(pin 175767 753 363));
((pin 175798 779 115),(pin 175797 753 368));
((pin 175826 779 117),(pin 175825 753 373));
((pin 175853 779 119),(pin 175852 753 378));
((pin 175880 779 121),(pin 175879 753 383));
((pin 175907 779 123),(pin 175906 753 388));
((pin 175939 779 125),(pin 175938 753 393));
((pin 175970 779 127),(pin 175968 753 398));
((pin 175996 779 129),(pin 175995 753 403));
((pin 176024 779 131),(pin 176023 753 408));
((pin 176051 779 133),(pin 176050 753 413));
((pin 176078 779 135),(pin 176077 753 418));
((pin 176109 779 137),(pin 176108 753 423));
((pin 176139 779 139),(pin 176138 753 428));
((pin 176165 779 141),(pin 176164 753 433));
((pin 176192 779 143),(pin 176191 753 438));
((pin 176220 779 145),(pin 176219 753 443));
((pin 176248 779 147),(pin 176246 753 448));
((pin 176279 779 149),(pin 176278 753 453));
((pin 176308 779 151),(pin 176307 753 458));
((pin 176336 779 153),(pin 176335 753 463));
((pin 176364 779 155),(pin 176363 753 468));
((pin 176391 779 157),(pin 176390 753 473));
((pin 176420 779 159),(pin 176419 753 478));
((pin 176450 779 161),(pin 176449 753 483));
((pin 176478 779 163),(pin 176477 753 488));
((pin 176506 779 165),(pin 176505 753 493));
((pin 176535 779 167),(pin 176533 753 498));
((pin 176561 779 169),(pin 176560 753 503));
((pin 176591 779 171),(pin 176590 753 508));
((pin 176622 779 173),(pin 176621 753 513));
((pin 176648 779 175),(pin 176647 753 518));
((pin 176677 779 177),(pin 176676 753 523));
((pin 176705 779 179),(pin 176704 754 1));
((pin 176732 779 181),(pin 176731 754 6));
((pin 176762 779 183),(pin 176761 754 11));
((pin 176793 779 185),(pin 176792 754 16));
((pin 176819 779 187),(pin 176818 754 21));
((pin 176847 779 189),(pin 176846 754 26));
((pin 176881 779 191),(pin 176880 754 31))].
Definition path q:=nth (Z.to_nat q) nodes (pin 0 0 0,pin 0 0 0).
Definition mark q:=PipelineLoadRawClock.clear (PipelineLoadRawClock.row q).

Definition pages:=Eval vm_compute in map (fun n=>existsb (Nat.eqb n) [753;754;779]%nat) (seq 0 857).
Definition check f n:=let q:=Z.of_nat n in let p:=path q in
 drive f (snd p) 1 (VExprBinOp VBinLOr (node 194032) (op (alloc (route q)))) &&
 drive f (fst p) 1 (VExprBinOp VBinLOr (op (snd p)) (op (kill (route q)))) &&
 drive f (mark q) 1 (VExprBinOp VBinLOr (op (fst p)) (hit q)).
Lemma cert:forallb (check (ResultCheck.cache pages)) (seq 0 64)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma release d st q:observed d st -> 0<=q<64 -> PhysicalGuard.read d st 2 true ->
 LdOwnerUpdate.allocated st q=false -> killed st q=false -> replay st q=false ->
 PipelineLoadSample.erased st q=false.
Proof.
 intros H Q P A K E.
 pose proof (proj1 (forallb_forall _ _) cert (Z.to_nat q) ltac:(apply in_seq;lia)) as D.
 unfold check in D. rewrite Z2Nat.id in D by lia. cbv zeta in D.
 rewrite !andb_true_iff in D. destruct D as [[D G] M]. apply drive_ok in D,G,M.
 destruct (NpcDeepLdGate.valid _ Q) as (_&_&Y&_&_&_&_&_&_&W&_&_&_&_&_&F&_).
 pose proof (ArbKill.invert d st H 194032 12 1238 2 true ltac:(vm_compute;reflexivity) P) as J.
 pose proof (CsrIrq.lor _ _ H _ _ _ _ _ _ _ D J (tap_bit _ _ H _ _ _ W)) as X.
 unfold LdOwnerUpdate.allocated,StqWrite.flag_of in A. rewrite Y,A in X.
 pose proof (CsrIrq.lor _ _ H _ _ _ _ _ _ _ G X (tap_bit _ _ H _ _ _ (width_of _ _ _ F))) as V.
 unfold killed in K. rewrite K in V.
 destruct (good_tap _ _ H 1 (t rp 64 q) ltac:(lia)
  ltac:(split;[vm_compute;auto|cbn [t offset size];lia])) as [B T].
 change (0<=bitSlice (word st 331950) q (q+1)<2) in B.
 change (ev d st (hit q)=NativeStore.value 1 (bitSlice (word st 331950) q (q+1))) in T.
 unfold replay in E. rewrite <-Reclaim.extract,Z.eqb_neq in E by lia.
 replace (bitSlice (word st 331950) q (q+1)) with 0 in T by lia.
 apply (ReadRoute.bit_value d st). apply (compute _ _ H _ _ _ _ _ _ M).
 unfold ev,RV.resize,RV.cast. cbn [evalExpr]. unfold ev in T.
 unfold PhysicalGuard.read in V. rewrite T. unfold op,node,rd in *. cbn [evalExpr]. rewrite V. reflexivity.
Qed.
Theorem retained init env s t q :
 DutTrace.legal init env s (S t) -> StqFastTypeQNoA.rv32im s (S t) -> 0<=q<64 ->
 2<NpcDeepLdKeep.state (fst(s(S t))) q ->
 PipelineLoadSample.erased (fst(s t)) q=false.
Proof.
 intros L N Q B. pose proof (StqFastTypeQNoA.plain _ _ _ _ L N) as NA.
 assert (S0:NpcDeepLdAg.sent (fst(s(S t))) q=true).
 { unfold NpcDeepLdAg.sent,NpcDeepLdState.busy. unfold NpcDeepLdKeep.state in B.
   rewrite andb_true_iff,!negb_true_iff,!Z.eqb_neq. lia. }
 pose proof (NpcDeepLdIqLsuBack.fresh _ _ _ _ _ L NA Q S0) as A.
 pose proof (proj1 (andb_prop _ _ S0)) as O.
 pose proof (proj1 (NpcDeepLdWindow.powered _ _ _ _ _ L Q O)) as T.
 destruct (NpcDeepLdState.step _ _ _ _ _ L Q O) as [Run V].
 destruct (ContGate.context _ _ _ _ (DutEdge.previous _ _ _ _ L)) as (d&H&R&U).
 destruct (ContGate.rst (fst(s t))) eqn:P;[|discriminate (Retire.unique _ _ _ _ _ Run U)].
 refine (release _ _ _ H Q R A _ _).
 - apply (NpcDeepLdProtect.safe _ _ H q Q (NpcDeepLdFlush.clear _ _ _ _ _ L Q O)).
   cbv zeta. rewrite A. intro M. destruct (Z.testbit _ _) eqn:X;[|reflexivity].
   exfalso. assert (Y:PipelineWriteBranch.victims (fst(s t)) q=true).
   { unfold PipelineWriteBranch.victims. now rewrite X,orb_true_r. }
   rewrite (PipelineWriteBranch.cleared _ _ _ _ _ L NA T Q M Y) in O. discriminate.
 - change (NpcDeepLdKeep.state (fst(s(S t))) q=word (fst(s t)) (id (incoming q))) in V.
   rewrite V,(forward _ _ H _ Q) in B. unfold value_in in B.
   destruct (replay _ _);[lia|reflexivity].
Qed.
Theorem step init env s t q :
 DutTrace.legal init env s (S t) -> StqFastTypeQNoA.rv32im s (S t) -> 0<=q<64 ->
 let a:=NpcDeepLdKeep.state (fst(s(S t))) q in
 a=6 \/ a=9 \/ a=10 -> PipelineLoadSample.erased (fst(s t)) q=false.
Proof. intros L N Q a D. exact (retained _ _ _ _ q L N Q ltac:(fold a;lia)). Qed.
End PipelineLoadErase.
