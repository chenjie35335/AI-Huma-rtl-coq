From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaNative HumaDutGuard.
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
From Huma Require Import HumaDutBus.
Import Bus.

From Huma Require Import HumaDutReadZero.

From Huma Require Import HumaDutNpcDeepVector HumaDutStqFastTypeTree HumaDutStqFastTypePins
 HumaDutStqFastTypeGate HumaDutStqFastTypeEval HumaDutMatchFtqLogic.
From Huma Require Import HumaDutNpcDeepDecode HumaDutNpcDeepPins HumaDutGprOpPins
 HumaDutGprPositiveOp HumaDutTrapLogic.
From Huma Require Import HumaDutPipelineImmediateDecode HumaDutGprOpRaw HumaDutGprPositiveMask.
Module PipelineImmediateRaw.
Import ReadZero NpcDeepVector PipelineImmediateDecode StqFastTypeTree StqFastTypeGate StqFastTypeEval.

Definition possible k:=legal k \/ k=103 \/ k=111.
Definition config k:=if (k=?103)||(k=?111) then NpcDeepVector.ctrl k else ctrl k.
Definition use_pc k:=(k=?23)||(k=?103)||(k=?111).
Definition category k:=if k=?103 then 2 else if k=?111 then 1 else 3.
Lemma configured i k : (i<8)%nat -> possible k ->
 let v:=StqFastTypeTree.bits (StqFastTypePins.port i) in exact_at v k=true /\ eval_at v k=observe (config k).
Proof.
 intros I [[->|[->| ->]]|[->| ->]].
 - exact (PipelineImmediateDecode.wires _ 19 I (or_introl eq_refl)).
 - exact (PipelineImmediateDecode.wires _ 23 I (or_intror (or_introl eq_refl))).
 - exact (PipelineImmediateDecode.wires _ 55 I (or_intror (or_intror eq_refl))).
 - exact (NpcDeepVector.wires _ 103 I (or_intror (or_introl eq_refl))).
 - exact (NpcDeepVector.wires _ 111 I (or_intror (or_intror eq_refl))).
Qed.
Lemma classified z k : 0<=z<2^22 -> observe z=observe (config k) -> possible k ->
  upper z=category k.
Proof.
  intros B E C. apply (f_equal (fun x=>Z.shiftr x 17)) in E.
  cbv beta in E. unfold observe in E. rewrite Z.shiftr_land in E.
  change (Z.land (upper z) (Z.ones 5) = Z.shiftr (Z.land (config k) 4189951) 17) in E.
  rewrite Z.land_ones,(Z.mod_small _ _ (upper_ok z B)) in E by lia.
  rewrite E. destruct C as [[->|[->| ->]]|[->| ->]];reflexivity.
Qed.
Lemma decode_fields d st i : observed d st -> (i<8)%nat ->
  let x:=StqFastTypePins.port i in let q:=queue x in let k:=code st q in
  possible k -> accepts st q=true ->
  word st (id (raw x)) = category k /\
  (legal k -> word st (id (NpcDeepDecode.imm (NpcDeepPins.pin i))) = PipelineImmediateDecode.immediate st k q) /\
  PhysicalGuard.read d st (id (valid x)) true /\
  word st (id (GprOpPins.pc (GprOpPins.pin i)))=Z.b2z (use_pc k) /\
  word st (id (GprOpPins.iw (GprOpPins.pin i)))=0 /\
  word st (id (GprOpPins.f7 (GprOpPins.pin i)))=pick st 7 (t q 43 36) /\
  word st (id (GprOpPins.f3 (GprOpPins.pin i)))=(if k=?19 then pick st 3 (t q 43 23) else 0).
Proof.
 intros H I x q k K Accepted.
 destruct (StqFastTypePins.each _ I) as (Q & T & A & D & _).
 fold x q in Q,T,A,D.
 destruct (NpcDeepVector.vector _ _ H _ Q _ T) as (z & P & O).
 destruct (configured _ _ I K) as [L0 M0].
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
 assert (Obs:observe (word st (id (root (bits x))))=observe (config k)) by now rewrite E.
 split;[rewrite (MatchFtqBus.same _ _ _ _ _ M);exact (classified _ _ (proj1 P) O K)|].
 split.
 { intro LK. assert (Eq:config k=ctrl k) by (destruct LK as [->|[->| ->]];reflexivity).
   rewrite Eq in Obs. exact (PipelineImmediateDecode.decode _ _ H _ _ _ _ _ (NpcDeepPins.verify _ I) Q U Obs LK V). }
 split;[exact V|].
 pose proof (selected_value _ _ H _ _ 10 U Obs ltac:(lia)) as Fn.
 pose proof (selected_value _ _ H _ _ 13 U Obs ltac:(lia)) as Bit.
 replace (Z.testbit (config k) 13) with (use_pc k) in Bit by (destruct K as [[->|[->| ->]]|[->| ->]];reflexivity).
 set (p:=GprOpPins.pin i).
 destruct (GprOpPins.verified _ I) as (_ & Pc & Iw & Sel & F3 & F7).
 fold p x q in Pc,Iw,Sel,F3,F7.
 pose proof (TrapLogic.band d st H _ _ _ _ _ (use_pc k) true Pc Bit V) as Pc0.
 pose proof (TrapLogic.band d st H _ _ _ _ _ false true Iw (GprOpRaw.rv32 _ _ H) V) as Iw0.
 split;[unfold word;rewrite (proj2 (PhysicalGuard.field _ _ _ _ Pc0)),andb_true_r;destruct (use_pc k);reflexivity|].
 split;[unfold word;rewrite (proj2 (PhysicalGuard.field _ _ _ _ Iw0));reflexivity|].
 split.
 { destruct (GprPositiveOp.piece_value _ _ H _ Q 36 7 ltac:(lia) ltac:(lia) ltac:(lia)) as [N7 E7].
   set (v:=pick st 7 (t q 43 36)) in *.
   refine (MatchFtqBus.same d st _ _ _ (conj N7 _)).
   apply (compute _ _ H _ _ _ _ _ _ F7).
   apply Pack.resize_same;[lia|exact N7|]. unfold ev,band,GprPositiveMask.spread7,op,node,join,RV.cast.
   cbn [evalExpr sfbits]. unfold ev in E7. unfold PhysicalGuard.read in V. rewrite E7,V.
   change (value 7 (Z.land (v mod 2^7 mod 2^7) (Z.ones 7))=value 7 v).
   now rewrite Z.land_ones,!Z.mod_mod,(Z.mod_small _ _ N7) by lia.
 }
 destruct (GprPositiveOp.piece_value _ _ H _ Q 23 3 ltac:(lia) ltac:(lia) ltac:(lia)) as [N3 E3].
 set (a:=if k=?19 then pick st 3 (t q 43 23) else 0).
 assert (N:0<=a<2^3) by (unfold a;destruct (k=?19);[exact N3|lia]).
 assert (Sel3:rd d st (id (GprOpPins.muxed p))=value 3 a).
 { apply (compute _ _ H _ _ _ _ _ _ Sel).
   apply Pack.resize_same;[lia|exact N|]. unfold ev. cbn [evalExpr]. unfold ev in Fn,E3.
   rewrite Fn,E3. unfold a. destruct K as [[Y|[Y|Y]]|[Y|Y]];rewrite Y;reflexivity. }
 refine (MatchFtqBus.same d st _ 3 a (conj N _)).
 apply (compute _ _ H _ _ _ _ _ _ F3).
 apply Pack.resize_same;[lia|exact N|]. unfold ev,band,GprOpPins.repeat3,op,node,join,RV.cast.
 cbn [evalExpr sfbits]. unfold rd in Sel3. unfold PhysicalGuard.read in V. rewrite Sel3,V.
 change (value 3 (Z.land (a mod 2^3 mod 2^3) (Z.ones 3))=value 3 a).
 now rewrite Z.land_ones,!Z.mod_mod,(Z.mod_small _ _ N) by lia.
Qed.
Lemma fields d st i : observed d st -> (i<8)%nat ->
  let x:=StqFastTypePins.port i in let q:=queue x in let k:=code st q in
  legal k -> accepts st q=true ->
  word st (id (raw x)) = 3 /\
  word st (id (NpcDeepDecode.imm (NpcDeepPins.pin i))) = PipelineImmediateDecode.immediate st k q /\
  PhysicalGuard.read d st (id (valid x)) true /\
  word st (id (GprOpPins.pc (GprOpPins.pin i)))=Z.b2z (k=?23) /\
  word st (id (GprOpPins.iw (GprOpPins.pin i)))=0 /\
  word st (id (GprOpPins.f7 (GprOpPins.pin i)))=pick st 7 (t q 43 36) /\
  word st (id (GprOpPins.f3 (GprOpPins.pin i)))=(if k=?19 then pick st 3 (t q 43 23) else 0).
Proof.
 intros H I x q k K V.
 destruct (decode_fields _ _ i H I (or_introl K) V) as (Ty&M&A&B&D&E&F).
 fold x q k in Ty,M,A,B,D,E,F.
 split;[rewrite Ty;destruct K as [->|[->| ->]];reflexivity|].
 split;[exact (M K)|]. split;[exact A|].
 split;[rewrite B;destruct K as [->|[->| ->]];reflexivity|exact (conj D (conj E F))].
Qed.
End PipelineImmediateRaw.
