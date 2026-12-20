import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R30K1N72

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,72,30⟩
def factors := Factors.ofNum 4253 5065 4402

private def p30 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d33e2603b32053600d33e2603b3205360000000000000000000d53e2603b32053600d53e2603b3205360000000000000000000d73e2603b32053600d73e2603b32053600cf8daf849fe868300cf3e2603b32053600d18daf849fe868300d13e2603b32053600d38daf849fe868300d33e2603b32053600d58daf849fe868300d53e2603b32053600d78daf849fe868300d73e2603b32053600d98daf849fe868300d9014856b0e6bd3⟩
private def g30 := p30.grid factors row 30 Table.last
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) (Suffix.last _ _) ck30

private def p29 : Recipe := ⟨41,65538,0xd5d7e0a737bbbf8000000000000000000000000000000000000d733ba6377b84b9000000000000000000000000000000000000d768ac623784e8a00d91255b045eeb4400d50a95302be30b200d96e30af2e9837100d563fd467adccfa00d9e85d5cd09376900d5d8625d14f1e2a00db44f13cc8d7b7200d7355d3b0d561fb00dba918db6e9208200d774cc63639e78d00dbcae9c40d8d69d00d325ba35dbdd749000000000000000000000000000000000000d71ea73b98267fb000000000000000000000000000000000000d775a06aa08d6d8000000000000000000000000000000000000d7b4aa572d93a3400d5721b8175fe47d00d544134ba1d1c2e00d5edfc956d35e8600d5b0aa12348b98f00d749427d2297abd00d71ef76e51d420a00d7b5941712e866100d777a658568068100d91c5c986a6356400d7c3a8aaa0abff900d91fd78c87940be00d338bc884705d94⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨126,65538,0xd79ed988f517a3800d7561bf580af31e00d7c42f9bfc5f62500d77211ecff3528d00d7daa229b5bd35c00d779ab9f31361c800d7d03d7c4e144e800d758e11f65abd3700d773791a3ed332600d58c7d1efec3eaf00d3bc555ed325f2c00cff483865a45fe3⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨416,68715,0xd700c0c4328c8fa00d704181457413c000d70649d319a8b2600d5407be446dd7f500d558de34febe43a00d566c2fe3c828bd00cfc6bde39e21a1800d1c581eacd9b75a00d3201f276b9e51b00db8deec031e66ca00d75cc5a4eec7e7900db71e711cbf52b200d73f8b641e1b3f100db40e21674cc05200d707c889aea8d4300d9f18b64d9b453800d56f940084ef69100d92a586d250d55f00d345adec9fb207300d3e06ad37713ce600cb00ba9ed56b6d700d5fda660aa435f500d7022a8079d65c000d7045c3f3c3dd2400d53d84a90a86ce000d555e6f9c26792500d563cbc3002bda900cfb871b183f36a400d1be5bd1c0845a100d31c8c1ae512c4000d9123c0457b93d000d75a5fed8e77d3300d7ff469b9952d8a00d73d51b97fdf00500d7bca7fbf48439d00d705daf5d13df4200d759eb60618017400d56c9cc54898b7c00d59ee22491c6f3200d3421ae0192679700d134b3e5ffc36c800c9df84b5bffcc6c⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨647,75675,0xd5092029c4b92bf00d50cbb4bb7588af0000000000000000000d320a503981c6ff00d3359fcf508103c0000000000000000000cd52a5d740fd14400cf3699514d0fbaa00db0cacc4bed76ce00d5c73c613dc9fa700d9c33c4a13c410800d576e764d8167f200d95c3932ccd022300d50f3761c7754ad00d7d8b72b8d6741900d343624f6b7111800d5d96dce7085e4600cfa6958376a28e500cf578031b541c5d00c73a60e6fa113650000000000000000000d5048f15a4680e800d50824829add5440000000000000000000d31a0b174b2093000d32ee773eab70d10000000000000000000cd362ef7239587000cf2744077bfca4f00d774bebe37ecf8e00d5c09d9ac92756d00d73a269fb8edd9e00d5713039ed78dfd00d5e62fe45c2565b00d50a9cb54efe81600d54b5673aa0e0e300d33c96a4124529700d34c908e5c14eed00cf9693baf20f0fa00cbd154d9fe6f35900c5f143471bfcc54⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨499,80774,0xd1ca864bea9c5e1000000000000000000000000000000000000cfc5bf6864391ff000000000000000000000000000000000000cb2290326c600c700d917472803919c300d3ce0b33ddd4e9c00d7b5ec1be6401bc00d361b9fc959c0d400d736c3d61afe7d700d1d0225244ef78500d57bc8805b1973300cfe37e8b6ffe70700d345ee3ad90d04d00cbe1e12e979525900cbacb475ef85c4a00c349ecc715d215c000000000000000000000000000000000000d1bbe43a6240277000000000000000000000000000000000000cfb1d1778ef78b2000000000000000000000000000000000000c9fae3d9897a42800d5852e0628a537800d3c28e1cb0f120a00d53272298cf69ae00d3582749c45dc9600d3b45544235c21300d1c16b9130df03100d30c02abc88137200cfcf24c82bccea100cfce200ed5aa22000cbb8d6157114daf00c9255eef510d6fc00c300ae8d353fd71⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨399,84964,0xd3541688897479f00d17b33c48c88fc500d1fc120589d3ec500d110ac44f6bf8d100d151f42a9443e9e00cf4667f4c29eb0a00cf7bc575f16b87900cd26c6ac5eab57a00cd1d3fefe2402ad00c79b102a7aaedc500c55f57de4d6d98300bdd360bcfbaa5aa⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨272,88696,0xcb90f0e2a90d66000cb9c7dbe2a855be00cba413b8e43b8b400c9118ae4344694300c93b39c84ab6b7800c952f9e915654608ec1683e2986280d300c390ec78b09289200c50815eab2813ea00d35ff8ceef1b6f100cf1896e51f42d6400d1f0c09c29ac76800cd7ec1c65de324700d132b970db893b000cba93ec7a03e76e00cf3687d6a4e685800c9620c24498328700cb8ae375771be8000c52f061cf79e74a00c3967f6f53e55c100bb678c60047a63700cb91eefb39a7f7800cb9d7bd6bb1fed500cba511d174d61cc00c9127e1ba27198f00c93c2cffb8e1bc400c953ed2083904ac8ec16e63a598e534f00c392fa58a16638900c5091cdaaaeb16600d1be83dde3721cb00cf192f0a836ed4e00d13cf1e0bc2955d00cd7f93b7fb2684400cf8952b408c1dec00cbaa3ce030d908700cd91fe4183fddc900c962ff5bb7ae2d300cb04bfb42dd471600c5300d0cf0084c500c30a2e1b82c35db00bb6af4de24aa4b6⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨385,91362,0xc7fe62eab61a56100c906083e6dd2a2f0000000000000000000c56a744b2098b7800c59c30ab4cc22290000000000000000000bf3d541793a509000c120841263a492200cfda3c0e1e7f05700cb759055ec3fff900cf451db7a5a43d900c9eead73546924400cd8689818422eeb00c90ac9cd52cc87600cb885b3dba3534b00c5bd47404d5c4cc00c90c38c9758819800c18e1707a04a34d00c128e89e556e57900b7f926b86a138e90000000000000000000c90038fbb679e9000c90712b4e8624e30000000000000000000c56bbf40c24365d00c59d8f209ed329c0000000000000000000bf3a3c85cf5c80400c1209ab7199518200cf2d703512d56f200cb77215d2be42ed00cd9fc24c00ea6a700c9f0b477e2d900e00cbf582b41d7e9e200c90bd64437b59e900c9fb824a7ab251100c5beb2152b6df5200c75ebe3b88fac0d00c18e5f3d3f2857300bf87e5e344ee21000b7c9fff8e3cc65b⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨473,92431,0xc549b93194d1c48000000000000000000000000000000000000c1f90243634c0e3000000000000000000000000000000000000bd1862e8105f4f900cd304b5d6d91df900c7dd22f2102abb500cb9d3753e11f15600c739310942f63d300c9ed7ec8dce833e00c55075f039c72b800c7f12590e70e79c00c31793f344e863800c5584fa75bee19b00bdc8cdf969975ee00bd8369f90feabb700b5283dc3c561e9a000000000000000000000000000000000000c5529a49af914fa000000000000000000000000000000000000c30433b3f97dd8e000000000000000000000000000000000000bd24f2ab8378cfe00cf5449c792afc8b00c7e9620c991a03700cdce180745180aa00c7412785a10a4b600cd13ef3807a4c5a00c5595c59f72d2b600cb15f9e5397194000c31f55f09303a7400c78109d35fc5dbb00bdd6eb3b3fb3ffc00bfb13d5a0dd4b7700b51ebb4d57064c8⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨938,92796,0xcbae23c93f6638600c53bb040be9419b00cb22c8225a7e3e900c39d137dc44405700c958f582b74356500c1b9a42e2167f3800c7562f17e1b4df800bf65969bc34c1a000c3c59159a565e0a00bb089c3fa28e1dc00bbf853546a7ce7c00b1765cb461b6db2⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨600,98069,0xbf23f9e37eb13ed00bf2cb938105201a00bf3277f276829ee00bb7bc825620fb3a00bbb24c33450023500bbd15c2b69a2ad600b51fd85f3a9f60b00b720883f9f85d4600b775957bd4b07a500c76934649f4236100c1f38bdd1f7ce1200c5cdb2ce7686e5000c1344b37f2bf6bf00c50257da9d6b76800bf3661f1c04525400c1e1b58c199303600bbe5123443c823300bf2b251200e097d00b7a9a2e2860e8df00b76472cd462862400af1f5d3827dc5f6⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨337,99158,0xbb7cb10dc92e03800bb86c7d3921193d0000000000000000000b906f63396ff41b00b9285e52bef7c4a0000000000000000000b1dd894c073b49600b3a2ff8afeb47ec00c3da837c920c21c00bf41ec198cfb39f00c32c850286aa64500bd8a733eea6cd0b00c14fafa0903583a00bb8dccf47aff8f200bf3ea073209a49200b93e90ed82ea01d00bba9738e2dce46800b51cacecb0f52fc00b3ee5bb3e8e939a00ab6ac9194007792⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨391,99327,0xb7feb63f9cb528a000000000000000000000000000000000000b57a035d324a706000000000000000000000000000000000000afa22c896b10fce00c136f1c621fb40e00bba22efd801d9df00bf89de4d4e71ea100bb00954d66211ab00bdb9c6ac73b6bb000b9045bd48aea7a200bba657f4a4bb5c200b59f600be8b1ac800b91a69a0a3f689100b14d44426be5ac700b13d279d493e17200a7aa0f52fd7c7e8⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨463,99632,0xbd9d4997b1839c700b912f4ae389440000bd04b4231d98f4500b74fd743dff49c900bb223403a1c46cd00b550fe5d5b3e6e300b90ff350423a87a00b3016a1ef38e82b00b558863f082b30000ad61c7505177fa900ad79f4e1ce4576d00a3c4f4004d7c6c6⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨337,100802,0xb18f265a90adb6100b19b131f342322100b1a2e817b973e9e00adf60f0d4232d0800af1f6dee01aa8fb00af342b6dd8214df8ea763b2e2509ac1f00a9697bf1d19b94400a9d6ffb2a9213dc00bb132dcb52f9d2500b5685c1b02fcea600b956360b687583200b3b0e145960d87300b774b45232e4a1d00b1a83e10daee59100b551a3673ff233f00af4154a5a0ed7b900b19411c474151da00ab0d02e7f75b14200a9c47bfb3203b1800a155794a4a3f9b7⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨306,101745,0xaf02a4a31891ff700af09886a4ae95870000000000000000000ab597da96dd1d3400ab85e5c670afb190000000000000000000a52eec1946a1bdd00a70923723de3ce800b76505a5020b26200b1cdfa0912a055900b5b8a20750bc59000b113b100fbe9f9a00b3df08fa98d6a5e00af0e53a0da4d06d00b1b98044b002ec500aba36914186c39b00af1cb3ce43bf35900a768fdcb3fd61ac00a740105a2e758e5009dc85955541a5ac⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨362,101892,0xab593e692197fbd000000000000000000000000000000000000a7f018f6a029ff8000000000000000000000000000000000000a30d56353c7845800b3d0cec0e6f666f00af2a544e9e7426900b31ee6befce741700ad64a8e4547a15c00b1394c400d5135b00ab600e3b21b005900af233ffe0e8dff800a910c71a712d7d500ab7a5019ee070e900a3aa25e40f7b19700a3a670f7034af2d009b115d7b634d2ef⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨432,102130,0xb133148d6a8834800ab8664994f2143300af79ee4bf9d10b000a9d114afc021cbc00ad9a3e249140eca00a7c6f4e0858726800ab76ecae407b82600a55306bd825a60500a7d038d9da7bac0009fcc8d2af62de0600a10018e17bc9d5f00972ab71388e9104⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨307,103185,0xa50e903251f1cdd00a5169ce23f23b0500a51be648c120c8b00a14ecb00954b8e400a17ebbc0976586200a19a0c990c4f1728e99e0db74980740a009bdf12e6ce64586009d36d2057fb095900ad97d361be1778000a7fef80834363c400abef99bd604847400a72be9f543701f100ab07d9434069ebe00a51f8058ca76e5b00a7d41d72d0c3eb800a1ab6201c214e7b00a513e86b23acbac009d62724c720b4a7009d3be1b7774774a0093cd11ac1a6b87a⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨282,103964,0xa1616dae9ea4df000a16ac18a6670a3900000000000000000009dd2359ede44174009f0683d1bedafa20000000000000000000979fce5ccc4fffc009965110edd48e9900ab08d1996e8523700a54852fdf50142800a94005aa5492b0200a37fcbe92597a5100a75506c16bbca7800a1713ee23b909bb00a534b994dc20ae1009f1a0e590ffd4c300a1891d2c2dd2e040099e2a62343143760099c48a797adaaa60091390328c4628fa⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨337,103949,0x9ddc60a98751fe90000000000000000000000000000000000009b5284cf53784d6000000000000000000000000000000000000957535d3d63756100a75a631c9b991a600a1aa8dd60089c3c00a5a365be9c63515009ff458804373ca100a3c1cb778a0d928009de5a6afd4a284100a19b933376ce027009b737e1b04d44c0009f0882861ee0671009722598dd2cac6d00972f1e97e197eca008d7d187e3a0d5ec⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,104060,0xa3cce22c99751f9009f1959bd4e3cdcd00a31685ea1a89f4e009d49506fd85fd8400a12962ad489bf47009b3d551871afa91009f0c09cc4ae990d0097d44eaae1e319c009b4982123ddafab009341531d676d8c5009374219de0ea90d008989d74c0e2e796⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,104698,0x97819c90342d0b300978c5ca6b0baaa6009793894196629e70093e3a573a388656009511c24ad287175009523d01be228f46008d5aad5095d1b16008f66790c78659af008fc33a77556ae4000a1300b50a803627009b724fadd81d988009f6c691dd2d9a560099acf0c8c7e3211009d7fd5b9e99706000979849837b3e959009b5206c781725d300952f28b22b239370097906102a81cde4008ffe0ee35565369008fb7f70381d8be400872ecf3d1861b69⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,104900,0x93e59e1877d19910093f2675631a81440000000000000000000913d1108648c44b0091654568129cf15000000000000000000089c54b9b86a63f9008bc9c600f0cc690009d79fbb81c797e40097cb3b25518f0ab009bc40c2c95ac943009709b43f8125fdb0099dd5af8ec6c7fb0093fb28632f2ac1b0097ac428bf34835300917f8f4ff2eb55700950cda1620a8fa1008d3b3e9f4a85a6b008ba596a9e0d1a01007f6c25e9d6ad2ad⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,104745,0x9128b70b744b9180000000000000000000000000000000000008d9033828de4e5800000000000000000000000000000000000087015147c4f21e10099c3d5ef04e74bd00951252233321c8e00990e96ecdd9760b00933e121a117dfea00971e06cf366df7b00912ee18fddc188e0093ff3d367466dd4008dbcb8acabe7e7b0091344fdbc1ba02c00891b7c6c9e83d2400850d47630327c3100791c476b2fdd223⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,105259,0x970be5399374a0a0091449ae8bda07b500953dfd445a71343008f73ed59afd9950009349272f91c312a008d56f3d481f51d40091177c8bd0a81db0089c52e21889d5e8008d231e098b30fb800833017ca2b47f4a007d12d670ef333a400000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,107413,0x893daebf18e59fd00894d8a090d87cbb008956846afb7c3c00085149b7636c12ef008561cf42a6f693f008587d15955c0e5d007977bffaac44886007dcb7c573da769d007f3a830805800f6009330acb0de687a3008d6e10efb22cdaa00915fcecf88ef3f0008b955ed0f2dfd78008f59c4401c6162400895ca27d37ed22b008d0a802864f510800859fd459a67776c0087b5aef7494e869007f6ca070f008a480000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,110267,0x85375d68ac01323008545accf1223fe60000000000000000000810a1f1568bafa900815518914d955cd0000000000000000000751b07e078ff7670079d9ceab906a83c008f403d6d05bd9b600897c87779bdacf1008d674922c6b546d00879819eac0a3219008b54c541a51128000854f2c95d54bdd8008900100ed5e465f008183518bc5f87330083c6b16e71a713a007b77fddf1d31bcd0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,112233,0x8131ce6e83500470000000000000000000000000000000000007d1d6f674f613100000000000000000000000000000000000007123da3c91c01e5008b3dbd66b166fe7008576b74aeb1127700895e3dd485d947300838a82f048be9b200874623e72656baa00813d07a21a36a720083e5014aa2882f8007d61cd8c279492c007fb9714d748429e00771b367f2d6c5550000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,113554,0x87307b86db12eb90081654610e08131d00854b40abe820ac8007f72976a49cdf9b00832e66f59d4fed4007d214262f613662007fb0bb35846031f00791f263295ce433007b61d85d9139941006d5ce7279432fb40000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 2045496275223047002518803325935058890522578751025019810533700994

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R30K1N72
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
