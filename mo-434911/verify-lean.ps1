param(
    [string]$Project = (Join-Path $PSScriptRoot '../.oma/formal-conjectures'),
    [string]$Lake = (Join-Path $PSScriptRoot '../.oma/lean-4.33.1-windows/bin/lake.exe'),
    [string]$Build = (Join-Path $Project ('.lake/build/mo434911-' + [guid]::NewGuid())),
    [string[]]$Modules = @('Sequence', 'StirlingDifference', 'BinaryBridge', 'MarkedPartitions', 'PrintedCoefficient',
        'SpectralBridge', 'SimplifiedCoefficient', 'Conjecture')
)
$ErrorActionPreference = 'Stop'
$source = (Resolve-Path -LiteralPath (Join-Path $PSScriptRoot 'lean')).Path
$lakeExe = (Get-Command $Lake).Source
$buildPath = [IO.Directory]::CreateDirectory($Build).FullName
$oldPath, $oldLean = $env:Path, $env:LEAN_PATH
Push-Location -LiteralPath $Project
try {
    $env:Path = (Split-Path $lakeExe) + [IO.Path]::PathSeparator + $oldPath
    $env:LEAN_PATH = $buildPath
    if ($oldLean) { $env:LEAN_PATH += [IO.Path]::PathSeparator + $oldLean }
    foreach ($name in $Modules) {
        Write-Output "Checking $name"
        & $lakeExe env lean "--root=$source" -o (Join-Path $buildPath "$name.olean") (Join-Path $source "$name.lean")
        if ($LASTEXITCODE -ne 0) { throw "Lean exited with $LASTEXITCODE in $name" }
    }
} finally {
    $env:Path, $env:LEAN_PATH = $oldPath, $oldLean
    Pop-Location
}
