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

From Huma Require Import HumaDutReadZero HumaDutPc HumaDutFetchLine.
Import Bus Pack Select ReadZero.
From Huma Require Import HumaDutDest HumaDutFtqPcIndex HumaDutReadBank HumaDutCapture HumaDutCapture0 HumaDutEdge HumaDutEdgeRetire.
Import FtqPcIndex.
From Huma Require Import HumaDutMatchFtq HumaDutMatchFtqLogic.
From Huma Require Import HumaDutWalkNextIqArray.
Import MatchFtqBus WalkIq.
From Huma Require Import HumaDutWalkNextIqMask HumaDutStqPack.
From Huma Require Import HumaDutWalkNextIqRead HumaDutArbBus HumaDutLoadCore HumaDutStqWrite HumaDutWalkNextIqFlat.
Import ArbBus LoadLogic.
From Huma Require Import HumaDutWbRobMask HumaDutPclenFifoData HumaDutPtabCount HumaDutPtabFlow HumaDutMatchFront HumaDutStq.
Module NpcDeepJalPtabGroup.
Definition taps:=[Tap 168111 8 None 116 342;
 Tap 168109 8 None 116 340;
 Tap 168107 8 None 116 338;
 Tap 168105 8 None 116 336;
 Tap 168026 8 None 116 325;
 Tap 168024 8 None 116 323;
 Tap 168021 8 None 116 321;
 Tap 168018 8 None 116 319;
 Tap 167935 8 None 116 308;
 Tap 167932 8 None 116 306;
 Tap 167928 8 None 116 304;
 Tap 167926 8 None 116 302;
 Tap 167854 8 None 116 291;
 Tap 167851 8 None 116 289;
 Tap 167849 8 None 116 287;
 Tap 167847 8 None 116 285;
 Tap 167771 8 None 116 274;
 Tap 167768 8 None 116 272;
 Tap 167765 8 None 116 270;
 Tap 167762 8 None 116 268;
 Tap 167682 8 None 116 257;
 Tap 167680 8 None 116 255;
 Tap 167677 8 None 116 253;
 Tap 167675 8 None 116 251;
 Tap 167605 8 None 116 240;
 Tap 167603 8 None 116 238;
 Tap 167601 8 None 116 236;
 Tap 167599 8 None 116 234;
 Tap 167528 8 None 116 223;
 Tap 167526 8 None 116 221;
 Tap 167524 8 None 116 219;
 Tap 167521 8 None 116 217;
 Tap 168117 10 None 116 343;
 Tap 168110 10 None 116 341;
 Tap 168108 10 None 116 339;
 Tap 168106 10 None 116 337;
 Tap 168033 10 None 116 326;
 Tap 168025 10 None 116 324;
 Tap 168022 10 None 116 322;
 Tap 168020 10 None 116 320;
 Tap 167942 10 None 116 309;
 Tap 167933 10 None 116 307;
 Tap 167930 10 None 116 305;
 Tap 167927 10 None 116 303;
 Tap 167860 10 None 116 292;
 Tap 167853 10 None 116 290;
 Tap 167850 10 None 116 288;
 Tap 167848 10 None 116 286;
 Tap 167778 10 None 116 275;
 Tap 167769 10 None 116 273;
 Tap 167767 10 None 116 271;
 Tap 167763 10 None 116 269;
 Tap 167688 10 None 116 258;
 Tap 167681 10 None 116 256;
 Tap 167678 10 None 116 254;
 Tap 167676 10 None 116 252;
 Tap 167611 10 None 116 241;
 Tap 167604 10 None 116 239;
 Tap 167602 10 None 116 237;
 Tap 167600 10 None 116 235;
 Tap 167534 10 None 116 224;
 Tap 167527 10 None 116 222;
 Tap 167525 10 None 116 220;
 Tap 167522 10 None 116 218;
 Tap 168104 3 None 125 141;
 Tap 168017 3 None 125 140;
 Tap 167925 3 None 125 139;
 Tap 167846 3 None 125 138;
 Tap 167761 3 None 125 137;
 Tap 167674 3 None 125 136;
 Tap 167598 3 None 125 135;
 Tap 167520 3 None 125 134;
 Tap 168100 1 None 161 556;
 Tap 168013 1 None 161 555;
 Tap 167921 1 None 161 554;
 Tap 167842 1 None 161 553;
 Tap 167756 1 None 161 552;
 Tap 167670 1 None 161 551;
 Tap 167594 1 None 161 550;
 Tap 167516 1 None 161 549;
 Tap 262235 32 None 867 425;
 Tap 262133 8 None 867 323;
 Tap 262251 6 None 867 441;
 Tap 262252 6 None 867 442;
 Tap 262249 6 None 867 439;
 Tap 262248 8 None 867 438;
 Tap 262247 11 None 867 437;
 Tap 262246 11 None 867 436;
 Tap 262245 11 None 867 435;
 Tap 262244 11 None 867 434;
 Tap 262243 11 None 867 433;
 Tap 262242 11 None 867 432;
 Tap 262241 11 None 867 431;
 Tap 262240 11 None 867 430;
 Tap 262239 11 None 867 429;
 Tap 262238 11 None 867 428;
 Tap 262237 11 None 867 427;
 Tap 262236 11 None 867 426;
 Tap 168055 1 None 191 184;
 Tap 167965 1 None 191 183;
 Tap 167882 1 None 191 182;
 Tap 167800 1 None 191 181;
 Tap 167710 1 None 191 180;
 Tap 167632 1 None 191 179;
 Tap 167555 1 None 191 178;
 Tap 167478 1 None 191 177;
 Tap 279470 76 None 307 42].
Definition lookup k := match find (fun t => Bus.key t =? k) taps with
  | Some t => t | None => Tap k 0 None 0 0 end.
Definition number (e:RV.expr) := match e with
  | VExprPriLiteral (VPriLiteralNumber (VNumberIntegral (VIntegralHex _ v))) => v
  | _ => 0 end.
Fixpoint reify (e:RV.expr) : ArbBus.bus :=
  match e with
  | VExprId k => Wire (Bus.size (lookup k)) (lookup k)
  | VExprPriSelectConstRange (VExprId k) a b =>
      let t := lookup k in Wire (number a-number b+1)
        (Tap k (Bus.size t) (Some (number b)) (Bus.page t) (Bus.index t))
  | VExprBinOp VBinBOr (VExprBinOp VBinShl (VExprCast _ l) _) r =>
    Cat (reify l) (reify r)
  | _ => Zero 0 end.
Definition group:=Eval vm_compute in
 match row_at cells 310 114 with
 | Some (RV.Eqn _ _ _ _ (VExprBinOp VBinBAnd (VExprCast _ (VExprCond _ g _)) _))=>reify g
 | _=>Zero 0 end.
Definition source st:=val st group.
Definition cache:=WbRobMask.cache [116;867;125;161;191;307]%nat.
Lemma ok b:PclenFifoData.well cache b -> ArbBus.valid b.
Proof.
 induction b as [n|n t|l X r Y];cbn [PclenFifoData.well ArbBus.valid].
 - auto.
 - unfold cache. rewrite WbRobMask.cache_ok. exact (fun x => x).
 - intros (L&R&W&N). exact (conj (X L) (conj (Y R) (conj W N))).
Qed.
Lemma group_valid : valid group.
Proof. apply ok;vm_compute;repeat constructor;discriminate. Qed.
Lemma size_group : width group=846.
Proof. vm_compute;reflexivity. Qed.
Lemma field_pc d st:observed d st -> StqWrite.cut (source st) 206 32=word st 262235.
Proof.
 intro H. exact (ArbBus.slice _ _ group 206 32 (Some (Tap 262235 32 None 867 425)) H
 group_valid ltac:(lia) ltac:(lia) ltac:(rewrite size_group;lia) ltac:(vm_compute;reflexivity)).
Qed.
Fixpoint double (n:nat) := match n with O=>group|S m=>Cat (double m) (double m) end.
Lemma many : valid (double 4).
Proof.
  assert (A:valid (double 0)) by exact group_valid.
  assert (B:valid (double 1)) by (split;[exact A|split;[exact A|vm_compute;repeat constructor;discriminate]]).
  assert (C:valid (double 2)) by (split;[exact B|split;[exact B|vm_compute;repeat constructor;discriminate]]).
  assert (D:valid (double 3)) by (split;[exact C|split;[exact C|vm_compute;repeat constructor;discriminate]]).
  split;[exact D|split;[exact D|vm_compute;repeat constructor;discriminate]].
Qed.
End NpcDeepJalPtabGroup.
