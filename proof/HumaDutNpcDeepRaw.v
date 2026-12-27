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
From Huma Require Import HumaDutNpcNextDirect HumaDutNpcNextIndirect HumaDutNpcNextField HumaDutNpcNextImm
  HumaDutStatusBits HumaDutExMulProduct HumaDutLoadHistory HumaDutPclenDecode HumaDutPclenIdu HumaDutMatchDecodeBus.
From Huma Require Import HumaDutNpcDeepFormats HumaDutNpcDeepVector HumaDutArb HumaDutArbGate
  HumaDutStqFastTypeTree HumaDutStqFastTypePins HumaDutStqFastTypeGate HumaDutStqFastTypeEval
  HumaDutGprPositiveBit HumaDutMatchFtqLogic.
From Huma Require Import HumaDutNpcDeepDecode HumaDutNpcDeepPins HumaDutStqFastTypeAlu
 HumaDutSeqFetch HumaDutGprOpPins HumaDutGprPositiveOp HumaDutTrapLogic HumaDutGprPositivePins.
Module NpcDeepRaw.
Import ReadZero NpcDeepVector StqFastTypeTree StqFastTypeGate StqFastTypeEval.
Definition classify k := if k=?99 then 4 else if k=?103 then 2 else 1.
Lemma classified z k : 0<=z<2^22 -> observe z=observe (ctrl k) -> legal k ->
  upper z=classify k.
Proof.
  intros B E C. apply (f_equal (fun x=>Z.shiftr x 17)) in E.
  cbv beta in E. unfold observe in E. rewrite Z.shiftr_land in E.
  change (Z.land (upper z) (Z.ones 5) = Z.shiftr (Z.land (ctrl k) 4189951) 17) in E.
  rewrite Z.land_ones,(Z.mod_small _ _ (upper_ok z B)) in E by lia.
  rewrite E. destruct C as [->|[->| ->]];reflexivity.
Qed.
Lemma fields d st i : observed d st -> (i<8)%nat ->
  let x:=StqFastTypePins.port i in let q:=queue x in let k:=code st q in
  legal k -> accepts st q=true ->
  word st (id (raw x)) = classify k /\
  word st (id (NpcDeepDecode.imm (NpcDeepPins.pin i))) = NpcDeepDecode.immediate st k q /\
  (k=99 -> word st (id (GprOpPins.f3 (GprOpPins.pin i))) = pick st 3 (t q 43 23)).
Proof.
 intros H I x q k K Accepted.
 destruct (StqFastTypePins.each _ I) as (Q & T & A & D & _).
 fold x q in Q,T,A,D.
 destruct (NpcDeepVector.vector _ _ H _ Q _ T) as (z & P & O).
 destruct (NpcDeepVector.wires _ _ I K) as [L0 M0].
 fold x q k in L0,M0,O. specialize (O L0). rewrite M0 in O.
 pose proof (MatchFtqBus.same _ _ _ _ _ P) as E.
 assert (U:atwidth (root (bits x)) 22).
 { destruct (bits x);cbn [tree root] in T |- *;
   [|destruct T as (_ & _ & _ & T)|destruct T as [_ [_ T]]];exact (width_of _ _ _ T). }
 destruct (good_tap d st H 5 (t (root (bits x)) 22 17) ltac:(lia)
   ltac:(split;[exact U|cbn [t offset size];lia])) as [L G].
 pose proof (upper_ok z (proj1 P)) as B.
 assert (J:pick st 5 (t (root (bits x)) 22 17)=upper z).
 { change (bitSlice (word st (id (root (bits x)))) 17 22=upper z).
   rewrite E,bitSlice_alt by lia. unfold bitSlice',upper. rewrite Z.shiftr_div_pow2 by lia.
   unfold upper in B. rewrite Z.shiftr_div_pow2 in B by lia. exact (Z.mod_small _ _ B). }
 rewrite J in G.
 assert (V:PhysicalGuard.read d st (id (valid x)) (accepts st q)).
 { destruct (good_tap d st H 1 (t q 43 10) ltac:(lia)
      ltac:(split;[exact Q|cbn [t offset size];lia])) as [K0 R].
   apply (compute _ _ H _ _ _ _ _ _ A). fold q.
   unfold ev,RV.resize,RV.cast,accepts in *. cbn [evalExpr sfbits]. rewrite R.
   destruct (bool1 _ K0) as [b Z]. rewrite Z. destruct b;reflexivity. }
 assert (M:good d st 5 (op (raw x)) (if accepts st q then upper z else 0)).
 { split;[destruct (accepts _ _);lia|].
   apply (compute _ _ H _ _ _ _ _ _ D).
   apply Pack.resize_same;[lia|destruct (accepts _ _);lia|].
   unfold ev,band,repeat5,op,join,node,RV.cast. cbn [evalExpr sfbits].
   unfold ev in G. unfold PhysicalGuard.read in V. rewrite G,V.
   destruct (accepts st q).
   - change (value 5 (Z.land (upper z mod 2^5 mod 2^5) (Z.ones 5))=value 5 (upper z)).
     now rewrite Z.land_ones,!Z.mod_mod,(Z.mod_small _ _ B) by lia.
   - change (value 5 (Z.land (upper z mod 2^5 mod 2^5) 0)=value 5 0). now rewrite Z.land_0_r. }
 rewrite Accepted in V,M.
 assert (Obs:observe (word st (id (root (bits x))))=observe (ctrl k)) by now rewrite E.
 split;[rewrite (MatchFtqBus.same _ _ _ _ _ M);exact (classified _ _ (proj1 P) O K)|].
 split;[exact (NpcDeepDecode.decode _ _ H _ _ _ _ _ (NpcDeepPins.verify _ I) Q U Obs K V)|].
 intro Br. subst k.
 pose proof (NpcDeepDecode.selected _ _ H _ _ 10 U Obs (or_intror (or_introl eq_refl))) as Fn.
 rewrite Br in Fn.
 set (p:=GprOpPins.pin i).
 destruct (GprOpPins.verified _ I) as (_ & _ & _ & Sel & F3 & _).
 fold p x q in Sel,F3.
 destruct (GprPositiveOp.piece_value _ _ H _ Q 23 3 ltac:(lia) ltac:(lia) ltac:(lia)) as [N3 E3].
 set (u:=pick st 3 (t q 43 23)) in *.
 assert (Sel3:rd d st (id (GprOpPins.muxed p))=value 3 u).
 { apply (compute _ _ H _ _ _ _ _ _ Sel).
   apply Pack.resize_same;[lia|exact N3|]. unfold ev. cbn [evalExpr]. unfold ev in Fn,E3.
   now rewrite Fn,E3. }
 refine (MatchFtqBus.same d st _ _ _ (conj N3 _)).
 apply (compute _ _ H _ _ _ _ _ _ F3).
 apply Pack.resize_same;[lia|exact N3|]. unfold ev,band,GprOpPins.repeat3,op,node,join,RV.cast.
 cbn [evalExpr sfbits]. unfold rd in Sel3. unfold PhysicalGuard.read in V. rewrite Sel3,V.
 change (value 3 (Z.land (u mod 2^3 mod 2^3) (Z.ones 3))=value 3 u).
 now rewrite Z.land_ones,!Z.mod_mod,(Z.mod_small _ _ N3) by lia.
Qed.
End NpcDeepRaw.
